module

public import PaperLib.Analysis.PDE.GaussianHeatFlow
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import Papers.arxiv_2112_14189.Section2
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Independence.CondExp

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 3: A Martingale Approach

This module formalizes Section 3 of `arXiv:2112.14189v1` (*Functional Equations for the Stochastic
Exponential* by B. Chikvinidze, M. Mania, and R. Tevzadze):

1. **Moment integrability and proof-line counterexample**:
   - `lemma_1`: every Borel-measurable strictly positive solution `f` of the functional equation
     on `ℳ^W(I)` satisfies `Integrable (fun ω ↦ |f t (W t ω)| ^ p) P` for all `t : ℝ≥0` and
     `p : ℝ`.
   - `exists_counterexample_lemma_1_proof_line_525`: explicit counterexample on
     `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` using `f u v = Real.exp (v - u / 2)` at
     `t = 2`, showing that `Real.log (f 1 (W 1 ω)) - Real.log (f 1 (W 2 ω - W 1 ω))` differs
     everywhere from `Real.log (f 2 (2 * W 1 ω - W 2 ω))` by `1`.
2. **Normalized and exponentially rescaled martingales**:
   - `proposition_2_i`: `N₁ t ω = f t (W t ω) / E[f t (W t)]` and
     `N₂ t ω = f t (W t ω) ^ 2 / E[f t (W t) ^ 2]` are strictly positive `(ℱ, P)`-martingales.
   - `proposition_2_ii` and `proposition_2`: existence of `l₁ l₂ : ℝ` with `l₁ ≤ l₂ / 2` such
     that `f t (W t) / exp (l₁ * t)`, `f t (W t) ^ 2 / exp (l₂ * t)`, and
     `f (4 * t) (2 * W t + t) / exp (l₂ * t)` are strictly positive `(ℱ, P)`-martingales.
3. **Martingale characterization via the backward heat equation**:
   - `SatisfiesMartingaleChar`: the three-martingale condition on `ℱ` and `W`.
   - `theorem_2_d_to_c`: direct backward heat-flow PDE proof (`backwardHeatFlow`) showing that
     every continuous strictly positive function with `f 0 0 = 1` satisfying
     `SatisfiesMartingaleChar` has the exponential form `f u v = Real.exp (c * v - (c / 2) * u)`
     for all `u ≥ 0`, `v ∈ ℝ`.
   - `theorem_2_tfae`: full equivalence of the semimartingale functional equation, the
     elementary Brownian functional equation, the exponential form, and the martingale
     characterization.

## Main declarations

* `Papers.arxiv_2112_14189.lemma_1`
* `Papers.arxiv_2112_14189.exists_counterexample_lemma_1_proof_line_525`
* `Papers.arxiv_2112_14189.proposition_2_i`, `Papers.arxiv_2112_14189.proposition_2_ii`,
  `Papers.arxiv_2112_14189.proposition_2`
* `Papers.arxiv_2112_14189.SatisfiesMartingaleChar`,
  `Papers.arxiv_2112_14189.satisfiesMartingaleChar_def`,
  `Papers.arxiv_2112_14189.satisfiesMartingaleChar_iff`
* `Papers.arxiv_2112_14189.theorem_2_d_to_c`, `Papers.arxiv_2112_14189.theorem_2_tfae`

## Source correspondence

* `main.tex` (Section 3, lines 496–672):
  - Lemma 1 (lines 502–536): `lemma_1`.
  - Proposition 2 (lines 538–593): `proposition_2_i`, `proposition_2_ii`, `proposition_2`.
  - Theorem 2 (lines 595–672): `SatisfiesMartingaleChar`, `theorem_2_d_to_c`, `theorem_2_tfae`.

## Formalization notes

* In `arXiv:2112.14189v1` (`main.tex`, proof of Lemma 1, line 525), the proof claims that for
  `X = ln f(t/2, W_{t/2})` and `Y = ln f(t/2, W_t - W_{t/2})`,
  `X - Y = ln f(t, 2 W_{t/2} - W_t)` `P`-a.s. On the canonical solution `f(u, v) = exp(v - u/2)`
  (`c = 1`) at `t = 2`, `X - Y = 2 W_1 - W_2` everywhere while
  `ln f(2, 2 W_1 - W_2) = 2 W_1 - W_2 - 1` everywhere, differing by `1 ≠ 0` (more generally by
  `(c / 2) * t` whenever `c ≠ 0` and `t > 0`). See `exists_counterexample_lemma_1_proof_line_525`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-! ### 1. Private Gaussian, measurability, and conditional expectation helpers -/

section PrivateHelpers

private lemma ae_pullback_eq_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : HasLaw Z (gaussianReal μ v) P) {g₁ g₂ : ℝ → ℝ} (hg : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ ω ∂P, g₁ (Z ω) = g₂ (Z ω) := by
  let S : Set ℝ := {x : ℝ | g₁ x ≠ g₂ x}
  let T : Set ℝ := toMeasurable volume S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume S
  have hST : S ⊆ T := subset_toMeasurable volume S
  have hT_vol : volume T = 0 := (measure_toMeasurable S).trans (ae_iff.mp hg)
  have hT_gauss : gaussianReal μ v T = 0 := gaussianReal_absolutelyContinuous μ hv hT_vol
  have hPT : P (Z ⁻¹' T) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hT_meas, hZ.map_eq, hT_gauss]
  exact ae_iff.mpr (measure_mono_null (fun ω (hω : g₁ (Z ω) ≠ g₂ (Z ω)) ↦ hST hω) hPT)

private lemma measurable_slice_of_nonneg {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    {u : ℝ} (hu : 0 ≤ u) : Measurable (f u) := by
  have hsub : Measurable (fun v : ℝ ↦ if 0 ≤ u then f u v else 1) :=
    hf_meas.comp (measurable_const.prodMk measurable_id)
  simpa only [hu, ↓reduceIte] using hsub

private lemma eq_of_ae_eq_gaussianReal_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0} (ht : t ≠ 0)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hae : (fun ω ↦ g₁ (W t ω)) =ᵐ[P] fun ω ↦ g₂ (W t ω)) (x : ℝ) :
    g₁ x = g₂ x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let U : Set ℝ := {y : ℝ | g₁ y ≠ g₂ y}
  have hU_open : IsOpen U := isClosed_diagonal.isOpen_compl.preimage (hg₁.prodMk hg₂)
  by_contra hne
  have hU_vol : 0 < volume U := hU_open.measure_pos volume ⟨x, hne⟩
  have hlaw : HasLaw (W t) (gaussianReal 0 t) P := hW.hasLaw_eval t
  have hPU_zero : P (W t ⁻¹' U) = 0 := ae_iff.mp (by
    filter_upwards [hae] with ω (hω : g₁ (W t ω) = g₂ (W t ω))
    simpa only [U, Set.mem_preimage, mem_ofPred_eq, not_not] using hω)
  have hgauss_zero : gaussianReal 0 t U = 0 := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hU_open.measurableSet]
    exact hPU_zero
  exact hU_vol.ne' (gaussianReal_absolutelyContinuous' 0 ht hgauss_zero)

private lemma condExp_comp_add_gaussianHeatFlow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioo 0 T)
    (hg_int : Integrable (fun ω ↦ g (W ⟨T, hT.le⟩ ω)) P) :
    P[fun ω ↦ g (W ⟨T, hT.le⟩ ω) | ℱ ⟨t, ht.1.le⟩] =ᵐ[P]
      fun ω ↦ backwardHeatFlow T g t (W ⟨t, ht.1.le⟩ ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let tnn : ℝ≥0 := ⟨t, ht.1.le⟩
  have htT : tnn ≤ Tnn := NNReal.coe_le_coe.mp ht.2.le
  let F : ℝ × ℝ → ℝ := fun p ↦ g (p.1 + p.2)
  have hF_sm : StronglyMeasurable F :=
    (hg_cont.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  have hX_meas : Measurable[ℱ tnn] (W tnn) := hW.adapted tnn
  have hY_meas : Measurable (W Tnn - W tnn) :=
    ((hW.adapted Tnn).mono (ℱ.le Tnn) le_rfl).sub ((hW.adapted tnn).mono (ℱ.le tnn) le_rfl)
  have hcomp_eq : (fun ω ↦ g (W Tnn ω)) = fun ω ↦ F (W tnn ω, (W Tnn - W tnn) ω) := by
    ext ω
    simp [F]
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le tnn) hX_meas hY_meas
    (hW.indep_sub htT) hF_sm (hcomp_eq ▸ hg_int)
  rw [hcomp_eq]
  refine hcond.trans (.of_forall fun ω ↦ ?_)
  dsimp only [F]
  rw [(hW.hasLaw_sub_of_le htT).map_eq]
  have hvar : Tnn - tnn = NNReal.mk (T - t) (sub_nonneg.mpr ht.2.le) :=
    Subtype.ext (NNReal.coe_sub htT)
  have hadd_law : (gaussianReal 0 (Tnn - tnn)).map (fun y : ℝ ↦ W tnn ω + y) =
      gaussianReal (W tnn ω) (NNReal.mk (T - t) (sub_nonneg.mpr ht.2.le)) := by
    rw [gaussianReal_map_const_add, zero_add, hvar]
  rw [← integral_map (by fun_prop) hg_cont.aestronglyMeasurable, hadd_law,
    ← backwardHeatFlow_eq_integral_gaussianReal ht.2 (W tnn ω)]

end PrivateHelpers

/-! ### 2. Moment integrability and proof-line counterexample -/

section Lemma1AndCounterexample

/-- Every Borel-measurable strictly positive solution of the functional equation on elementary
Brownian integrals has finite moments of every real order `p` at every time `t : ℝ≥0`. -/
theorem lemma_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f)
    (t : ℝ≥0) (p : ℝ) :
    Integrable (fun ω ↦ |f t (W t ω)| ^ p) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨c, hf00, hslice, _⟩ := theorem_1_measurable_b'_to_c' hW hc hf_meas hf_pos hf_lob
  rcases eq_or_ne t 0 with rfl | ht
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω, hf00]
  · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hae := ae_pullback_eq_of_hasLaw_gaussianReal ht (hW.hasLaw_eval t) (hslice t ht_pos)
    have hint : Integrable (fun ω ↦ Real.exp (-(p * (c / 2) * t)) *
        Real.exp ((p * c) * W t ω)) P :=
      (hW.integrable_exp_mul_eval (p * c) t).const_mul _
    refine hint.congr ?_
    filter_upwards [hae] with ω hω
    rw [hω, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring

/-- Counterexample showing that for the canonical stochastic-exponential solution
`f u v = Real.exp (v - u / 2)`, the intermediate equality
`ln f(t/2, W_{t/2}) - ln f(t/2, W_t - W_{t/2}) = ln f(t, 2 W_{t/2} - W_t)` fails everywhere at
`t = 2` (the two sides differ by `1 ≠ 0` on every sample path). -/
theorem exists_counterexample_lemma_1_proof_line_525 :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    ∃ (hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi)
      (f : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry f) ∧
      (∀ u v : ℝ, 0 < f u v) ∧
      SatisfiesLobSemimartingale ℱ stdWienerInfinitePi f ∧
      SatisfiesLobElementary hW f ∧
      ¬ (fun ω ↦ Real.log (f 1 (gluedWienerProcess 1 ω)) -
          Real.log (f 1 (gluedWienerProcess 2 ω - gluedWienerProcess 1 ω))) =ᵐ[
            stdWienerInfinitePi]
        (fun ω ↦ Real.log (f 2 (2 * gluedWienerProcess 1 ω - gluedWienerProcess 2 ω))) := by
  intro hm ℱ
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (v - u / 2)
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1 / 2))
    fun_prop
  have hf_pos : ∀ u v : ℝ, 0 < f u v := fun u v ↦ Real.exp_pos _
  have hform : ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (1 * v - (1 / 2) * u) := fun u _ v ↦ by
    dsimp [f]; congr 1; ring
  have hsem : SatisfiesLobSemimartingale ℱ stdWienerInfinitePi f :=
    theorem_1_c_to_a hform
  have hlob : SatisfiesLobElementary hW f :=
    theorem_1_a_to_b hW (.of_forall continuous_gluedWienerProcess) hsem
  refine ⟨hW, f, hf_cont, hf_pos, hsem, hlob, fun hae ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hae.exists
  dsimp only [f] at hω
  rw [Real.log_exp, Real.log_exp, Real.log_exp] at hω
  linarith

end Lemma1AndCounterexample

/-! ### 3. Normalized and exponentially rescaled martingales -/

section Proposition2

/-- Part (i) of the martingale consequence: for any Borel-measurable strictly positive solution `f`
of the elementary Brownian functional equation, the mean-normalized processes
`N₁ t ω = f t (W t ω) / E[f t (W t)]` and `N₂ t ω = f t (W t ω) ^ 2 / E[f t (W t) ^ 2]` are
strictly positive `(ℱ, P)`-martingales. -/
theorem proposition_2_i {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f) :
    (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) / ∫ ω', f t (W t ω') ∂P) ∧
    (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) ^ 2 / ∫ ω', f t (W t ω') ^ 2 ∂P) ∧
    Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / ∫ ω', f t (W t ω') ∂P) ℱ P ∧
    Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / ∫ ω', f t (W t ω') ^ 2 ∂P) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨c, hf00, hslice, _⟩ := theorem_1_measurable_b'_to_c' hW hc hf_meas hf_pos hf_lob
  have hf1_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P := fun t ↦
    (lemma_1 hW hc hf_meas hf_pos hf_lob t 1).congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.rpow_one, abs_of_pos (hf_pos t t.coe_nonneg (W t ω))])
  have hf2_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω) ^ 2) P := fun t ↦
    (lemma_1 hW hc hf_meas hf_pos hf_lob t 2).congr (.of_forall fun ω ↦ by
      dsimp only
      rw [abs_of_pos (hf_pos t t.coe_nonneg (W t ω)), Real.rpow_two])
  have hint1_pos : ∀ t : ℝ≥0, 0 < ∫ ω', f t (W t ω') ∂P := fun t ↦ by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hf_pos t t.coe_nonneg (W t ω)).le)
      (hf1_int t)]
    have hsupp : Function.support (fun ω ↦ f t (W t ω)) = univ :=
      eq_univ_of_forall fun ω ↦ (hf_pos t t.coe_nonneg (W t ω)).ne'
    rw [hsupp]
    simp
  have hint2_pos : ∀ t : ℝ≥0, 0 < ∫ ω', f t (W t ω') ^ 2 ∂P := fun t ↦ by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg (f t (W t ω))) (hf2_int t)]
    have hsupp : Function.support (fun ω ↦ f t (W t ω) ^ 2) = univ :=
      eq_univ_of_forall fun ω ↦ pow_ne_zero 2 (hf_pos t t.coe_nonneg (W t ω)).ne'
    rw [hsupp]
    simp
  have hf1_eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      f t (W t ω) = Real.exp (((c ^ 2 - c) / 2) * t) * exponentialMartingale c W t ω := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf00, exponentialMartingale_def]
    · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      filter_upwards [ae_pullback_eq_of_hasLaw_gaussianReal ht (hW.hasLaw_eval t)
        (hslice t ht_pos)] with ω hω
      rw [hω, exponentialMartingale_def, ← Real.exp_add]
      congr 1
      ring
  have hf2_eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      f t (W t ω) ^ 2 =
        Real.exp ((2 * c ^ 2 - c) * t) * exponentialMartingale (2 * c) W t ω := by
    intro t
    filter_upwards [hf1_eq t] with ω hω
    rw [hω, mul_pow, exponentialMartingale_def, exponentialMartingale_def, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hI1 : ∀ t : ℝ≥0, ∫ ω', f t (W t ω') ∂P = Real.exp (((c ^ 2 - c) / 2) * t) := fun t ↦ by
    rw [integral_congr_ae (hf1_eq t), integral_const_mul,
      hW.integral_exponentialMartingale c t, mul_one]
  have hI2 : ∀ t : ℝ≥0, ∫ ω', f t (W t ω') ^ 2 ∂P = Real.exp ((2 * c ^ 2 - c) * t) := fun t ↦ by
    rw [integral_congr_ae (hf2_eq t), integral_const_mul,
      hW.integral_exponentialMartingale (2 * c) t, mul_one]
  have hN1_adp : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ f t (W t ω) / ∫ ω', f t (W t ω') ∂P) :=
    fun t ↦ (((measurable_slice_of_nonneg hf_meas t.coe_nonneg).comp
      (hW.adapted t)).div_const _).stronglyMeasurable
  have hN2_adp :
      StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / ∫ ω', f t (W t ω') ^ 2 ∂P) :=
    fun t ↦ (((((measurable_slice_of_nonneg hf_meas t.coe_nonneg).comp
      (hW.adapted t)).pow_const 2).div_const _)).stronglyMeasurable
  refine ⟨fun t ω ↦ div_pos (hf_pos t t.coe_nonneg (W t ω)) (hint1_pos t),
    fun t ω ↦ div_pos (sq_pos_of_pos (hf_pos t t.coe_nonneg (W t ω))) (hint2_pos t), ?_, ?_⟩
  · refine (hW.martingale_exponentialMartingale c).congr hN1_adp fun t ↦ ?_
    filter_upwards [hf1_eq t] with ω hω
    rw [hω, hI1 t, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  · refine (hW.martingale_exponentialMartingale (2 * c)).congr hN2_adp fun t ↦ ?_
    filter_upwards [hf2_eq t] with ω hω
    rw [hω, hI2 t, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- Part (ii) of the martingale consequence: for any Borel-measurable strictly positive solution
`f` of the elementary Brownian functional equation, there exist constants `l₁ ≤ l₂ / 2` such that
`f t (W t) / exp (l₁ * t)`, `f t (W t) ^ 2 / exp (l₂ * t)`, and
`f (4 * t) (2 * W t + t) / exp (l₂ * t)` are all strictly positive `(ℱ, P)`-martingales. -/
theorem proposition_2_ii {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f) :
    ∃ l₁ l₂ : ℝ, l₁ ≤ l₂ / 2 ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) / Real.exp (l₁ * t)) ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨c, hf00, hslice, _⟩ := theorem_1_measurable_b'_to_c' hW hc hf_meas hf_pos hf_lob
  let l₁ : ℝ := (c ^ 2 - c) / 2
  let l₂ : ℝ := 2 * c ^ 2 - c
  have hle : l₁ ≤ l₂ / 2 := by
    have hdiff : l₂ / 2 - l₁ = c ^ 2 / 2 := by dsimp [l₁, l₂]; ring
    linarith [sq_nonneg c]
  have hM₁_adp : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) :=
    fun t ↦ (((measurable_slice_of_nonneg hf_meas t.coe_nonneg).comp
      (hW.adapted t)).div_const _).stronglyMeasurable
  have hM₂_adp : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) :=
    fun t ↦ ((((measurable_slice_of_nonneg hf_meas t.coe_nonneg).comp
      (hW.adapted t)).pow_const 2).div_const _).stronglyMeasurable
  have hM₃_adp :
      StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) :=
    fun t ↦ by
      have h4t : 0 ≤ 4 * (t : ℝ) := by positivity
      have hm_arg : Measurable[ℱ t] (fun ω ↦ 2 * W t ω + (t : ℝ)) :=
        ((hW.adapted t).const_mul 2).add_const (t : ℝ)
      exact (((measurable_slice_of_nonneg hf_meas h4t).comp hm_arg).div_const _).stronglyMeasurable
  have hM₁ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P := by
    refine (hW.martingale_exponentialMartingale c).congr hM₁_adp fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf00, exponentialMartingale_def]
    · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      filter_upwards [ae_pullback_eq_of_hasLaw_gaussianReal ht (hW.hasLaw_eval t)
        (hslice t ht_pos)] with ω hω
      rw [hω, exponentialMartingale_def, ← Real.exp_sub]
      congr 1
      dsimp [l₁]
      ring
  have hM₂ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P := by
    refine (hW.martingale_exponentialMartingale (2 * c)).congr hM₂_adp fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf00, exponentialMartingale_def]
    · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      filter_upwards [ae_pullback_eq_of_hasLaw_gaussianReal ht (hW.hasLaw_eval t)
        (hslice t ht_pos)] with ω hω
      rw [hω, exponentialMartingale_def, ← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      dsimp [l₂]
      ring
  have hM₃ :
      Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P := by
    refine (hW.martingale_exponentialMartingale (2 * c)).congr hM₃_adp fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf00, exponentialMartingale_def]
    · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      have h4t_pos : (0 : ℝ) < 4 * (t : ℝ) := by positivity
      have h4t_ne : (4 * t : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) ht
      have hlaw4 : HasLaw (fun ω ↦ 2 * W t ω + t) (gaussianReal t (4 * t)) P := by
        have h1 := gaussianReal_const_mul (hW.hasLaw_eval t) 2
        have h2 := gaussianReal_add_const h1 (t : ℝ)
        have hμ : 2 * (0 : ℝ) + (t : ℝ) = (t : ℝ) := by ring
        have hv : NNReal.mk (2 ^ 2) (sq_nonneg _) * t = 4 * t := by
          ext; norm_num
        rwa [hμ, hv] at h2
      filter_upwards [ae_pullback_eq_of_hasLaw_gaussianReal h4t_ne hlaw4
        (hslice (4 * t) h4t_pos)] with ω hω
      rw [hω, exponentialMartingale_def, ← Real.exp_sub]
      congr 1
      dsimp [l₂]
      ring
  refine ⟨l₁, l₂, hle,
    fun t ω ↦ div_pos (hf_pos t t.coe_nonneg (W t ω)) (Real.exp_pos _),
    fun t ω ↦ div_pos (sq_pos_of_pos (hf_pos t t.coe_nonneg (W t ω))) (Real.exp_pos _),
    fun t ω ↦ div_pos (hf_pos (4 * t) (by positivity) (2 * W t ω + t)) (Real.exp_pos _),
    hM₁, hM₂, hM₃⟩

/-- Combined martingale statement: both the mean-normalized processes and the exponentially
rescaled processes with `l₁ ≤ l₂ / 2` are strictly positive `(ℱ, P)`-martingales. -/
theorem proposition_2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f) :
    ((∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) / ∫ ω', f t (W t ω') ∂P) ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) ^ 2 / ∫ ω', f t (W t ω') ^ 2 ∂P) ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / ∫ ω', f t (W t ω') ^ 2 ∂P) ℱ P) ∧
    (∃ l₁ l₂ : ℝ, l₁ ≤ l₂ / 2 ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) / Real.exp (l₁ * t)) ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ∧
      (∀ t : ℝ≥0, ∀ ω : Ω, 0 < f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P ∧
      Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P) :=
  ⟨proposition_2_i hW hc hf_meas hf_pos hf_lob, proposition_2_ii hW hc hf_meas hf_pos hf_lob⟩

end Proposition2

/-! ### 4. Martingale characterization and backward heat PDE proof -/

section Theorem2

/-- Martingale characterization condition for a two-variable function `f`: there exist
constants `l₁ l₂ : ℝ` such that `f(t, W_t) / exp (l₁ * t)`, `f(t, W_t)^2 / exp (l₂ * t)`, and
`f(4 * t, 2 * W_t + t) / exp (l₂ * t)` are `(ℱ, P)`-martingales. -/
def SatisfiesMartingaleChar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ,
    Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P ∧
    Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P ∧
    Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P

/-- Definitional unfolding lemma for `SatisfiesMartingaleChar`. -/
theorem satisfiesMartingaleChar_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ → ℝ) :
    SatisfiesMartingaleChar ℱ P W f =
      (∃ l₁ l₂ : ℝ,
        Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P ∧
        Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P ∧
        Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P) :=
  rfl

/-- Definitional `↔` characterization of `SatisfiesMartingaleChar`. -/
@[simp, grind =]
theorem satisfiesMartingaleChar_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ → ℝ) :
    SatisfiesMartingaleChar ℱ P W f ↔
      ∃ l₁ l₂ : ℝ,
        Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P ∧
        Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P ∧
        Martingale (fun (t : ℝ≥0) ω ↦ f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t)) ℱ P :=
  Iff.rfl

private lemma martingaleChar_heatFlow_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (g : ℝ → ℝ → ℝ)
    (hg_cont : ∀ s : ℝ, 0 ≤ s → Continuous (g s))
    (hM : Martingale (fun (t : ℝ≥0) ω ↦ g t (W t ω)) ℱ P) {T : ℝ} (hT : 0 < T) :
    Integrable (g T) (gaussianReal 0 (NNReal.mk T hT.le)) ∧
      ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ x : ℝ, g t x = backwardHeatFlow T (g T) t x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hTnn : (Tnn : ℝ) = T := rfl
  have hP_int : Integrable (fun ω ↦ g T (W Tnn ω)) P := by
    have h := hM.integrable Tnn
    rwa [hTnn] at h
  have hG_int : Integrable (g T) (gaussianReal 0 Tnn) := by
    have hmap : Integrable (g T) (P.map (W Tnn)) :=
      (integrable_map_measure (by rw [(hW.hasLaw_eval Tnn).map_eq]; exact
        (hg_cont T hT.le).aestronglyMeasurable) (hW.hasLaw_eval Tnn).aemeasurable).mpr hP_int
    rwa [(hW.hasLaw_eval Tnn).map_eq] at hmap
  refine ⟨hG_int, fun {t} ht x ↦ ?_⟩
  let tnn : ℝ≥0 := ⟨t, ht.1.le⟩
  have htnn : (tnn : ℝ) = t := rfl
  have htT : tnn ≤ Tnn := NNReal.coe_le_coe.mp ht.2.le
  have ht_ne : tnn ≠ 0 := Subtype.coe_ne_coe.mp ht.1.ne'
  have hcond1 := hM.condExp_ae_eq htT
  rw [hTnn, htnn] at hcond1
  have hcond2 := condExp_comp_add_gaussianHeatFlow hW (hg_cont T hT.le) hT ht hP_int
  have hae : (fun ω ↦ g t (W tnn ω)) =ᵐ[P] fun ω ↦ backwardHeatFlow T (g T) t (W tnn ω) :=
    hcond1.symm.trans hcond2
  have hcontU : Continuous (fun y : ℝ ↦ backwardHeatFlow T (g T) t y) :=
    continuousOn_univ.mp <| (continuousOn_backwardHeatFlow hT hG_int).comp
      (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun y _ ↦ ⟨ht, mem_univ _⟩
  exact eq_of_ae_eq_gaussianReal_continuous hW ht_ne (hg_cont t ht.1.le) hcontU hae x

private lemma martingaleChar_pde_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ))
    {l₁ l₂ : ℝ}
    (hM₁ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P)
    (hM₂ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P)
    {T : ℝ} (hT : 0 < T) :
    (∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ y : ℝ, HasDerivAt (f t) (deriv (f t) y) y) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) (Ioo 0 T ×ˢ univ) ∧
    ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ x : ℝ, deriv (f t) x ^ 2 = (l₂ - 2 * l₁) * f t x ^ 2 := by
  have hcont_t : ∀ s : ℝ, 0 ≤ s → Continuous (fun x : ℝ ↦ f s x) := fun s hs ↦
    continuousOn_univ.mp (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hs, mem_univ _⟩)
  let g₁ : ℝ → ℝ → ℝ := fun s z ↦ f s z / Real.exp (l₁ * s)
  let g₂ : ℝ → ℝ → ℝ := fun s z ↦ f s z ^ 2 / Real.exp (l₂ * s)
  obtain ⟨hg₁_int, hU_eq⟩ := martingaleChar_heatFlow_eq hW g₁
    (fun s hs ↦ (hcont_t s hs).div_const _) hM₁ hT
  obtain ⟨hg₂_int, hV_eq⟩ := martingaleChar_heatFlow_eq hW g₂
    (fun s hs ↦ ((hcont_t s hs).pow 2).div_const _) hM₂ hT
  have hf_x_hasDeriv : ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ y : ℝ,
      HasDerivAt (f t) (deriv (backwardHeatFlow T (g₁ T) t) y * Real.exp (l₁ * t)) y := by
    intro t ht y
    have hfun : f t = fun z ↦ backwardHeatFlow T (g₁ T) t z * Real.exp (l₁ * t) := by
      ext z
      rw [← hU_eq ht z, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    rw [hfun]
    exact ((hasDerivAt_backwardHeatFlow_x hT hg₁_int ht y).differentiableAt.hasDerivAt).mul_const
      _
  have hf_x_eq : ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ y : ℝ,
      deriv (f t) y = deriv (backwardHeatFlow T (g₁ T) t) y * Real.exp (l₁ * t) :=
    fun ht y ↦ (hf_x_hasDeriv ht y).deriv
  have hf_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) (Ioo 0 T ×ˢ univ) := by
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv (backwardHeatFlow T (g₁ T) p.1) p.2 * Real.exp (l₁ * p.1))
        (Ioo 0 T ×ˢ univ) :=
      (continuousOn_deriv_backwardHeatFlow_x hT hg₁_int).mul
        (Continuous.continuousOn (by fun_prop))
    exact hcont.congr fun p hp ↦ hf_x_eq hp.1 p.2
  refine ⟨fun ht y ↦ (hf_x_hasDeriv ht y).differentiableAt.hasDerivAt, hf_x_cont, ?_⟩
  intro t ht x
  have hU_deriv_x : HasDerivAt (fun y ↦ deriv (backwardHeatFlow T (g₁ T) t) y)
      (deriv (fun y ↦ deriv (backwardHeatFlow T (g₁ T) t) y) x) x :=
    (hasDerivAt_deriv_backwardHeatFlow_x hT hg₁_int ht x).differentiableAt.hasDerivAt
  have hf_xx_hasDeriv : HasDerivAt (fun y ↦ deriv (f t) y)
      (deriv (fun y ↦ deriv (backwardHeatFlow T (g₁ T) t) y) x * Real.exp (l₁ * t)) x := by
    have hfun : (fun y ↦ deriv (f t) y) =
        fun y ↦ deriv (backwardHeatFlow T (g₁ T) t) y * Real.exp (l₁ * t) :=
      funext fun y ↦ hf_x_eq ht y
    rw [hfun]
    exact hU_deriv_x.mul_const _
  have hf_xx_eq : deriv (fun y ↦ deriv (f t) y) x =
      deriv (fun y ↦ deriv (backwardHeatFlow T (g₁ T) t) y) x * Real.exp (l₁ * t) :=
    hf_xx_hasDeriv.deriv
  have hU_deriv_t : HasDerivAt (fun s ↦ backwardHeatFlow T (g₁ T) s x)
      (deriv (fun s ↦ backwardHeatFlow T (g₁ T) s x) t) t :=
    (hasDerivAt_backwardHeatFlow_t hT hg₁_int ht x).differentiableAt.hasDerivAt
  have hexp1 : HasDerivAt (fun s ↦ Real.exp (l₁ * s)) (l₁ * Real.exp (l₁ * t)) t :=
    (((hasDerivAt_id t).const_mul l₁).exp).congr_deriv (by simp [mul_comm])
  have hf_t_hasDeriv : HasDerivAt (fun s ↦ f s x)
      (deriv (fun s ↦ backwardHeatFlow T (g₁ T) s x) t * Real.exp (l₁ * t) +
        backwardHeatFlow T (g₁ T) t x * (l₁ * Real.exp (l₁ * t))) t := by
    have hev : (fun s ↦ f s x) =ᶠ[𝓝 t]
        fun s ↦ backwardHeatFlow T (g₁ T) s x * Real.exp (l₁ * s) :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        dsimp only
        rw [← hU_eq hs x, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact (hU_deriv_t.mul hexp1).congr_of_eventuallyEq hev
  have hf_t_eq : deriv (fun s ↦ f s x) t =
      deriv (fun s ↦ backwardHeatFlow T (g₁ T) s x) t * Real.exp (l₁ * t) + l₁ * f t x := by
    rw [hf_t_hasDeriv.deriv, ← hU_eq ht x]
    dsimp only [g₁]
    have hne : Real.exp (l₁ * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have heq1 : deriv (fun s ↦ f s x) t + (1 / 2) * deriv (fun y ↦ deriv (f t) y) x -
      l₁ * f t x = 0 := by
    have hpde := backwardHeatFlow_heat_eq hT hg₁_int ht x
    have hmul := congrArg (· * Real.exp (l₁ * t)) hpde
    rw [zero_mul, add_mul, mul_assoc] at hmul
    rw [hf_t_eq, hf_xx_eq]
    linarith
  have hV_deriv_x : ∀ y : ℝ, HasDerivAt (backwardHeatFlow T (g₂ T) t)
      (2 * f t y * deriv (f t) y * Real.exp (-(l₂ * t))) y := by
    intro y
    have hfun : backwardHeatFlow T (g₂ T) t =
        fun z ↦ f t z ^ 2 * Real.exp (-(l₂ * t)) := by
      ext z
      rw [← hV_eq ht z]
      dsimp only [g₂]
      rw [div_eq_mul_inv, Real.exp_neg]
    rw [hfun]
    have hfx_y : HasDerivAt (f t) (deriv (f t) y) y :=
      (hf_x_hasDeriv ht y).differentiableAt.hasDerivAt
    refine ((hfx_y.pow 2).mul_const _).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hV_deriv_xx : HasDerivAt (fun y ↦ deriv (backwardHeatFlow T (g₂ T) t) y)
      ((2 * deriv (f t) x ^ 2 + 2 * f t x * deriv (fun y ↦ deriv (f t) y) x) *
        Real.exp (-(l₂ * t))) x := by
    have hfun : (fun y ↦ deriv (backwardHeatFlow T (g₂ T) t) y) =
        fun y ↦ (2 * f t y * deriv (f t) y) * Real.exp (-(l₂ * t)) :=
      funext fun y ↦ (hV_deriv_x y).deriv
    rw [hfun]
    have hfx_x : HasDerivAt (f t) (deriv (f t) x) x :=
      (hf_x_hasDeriv ht x).differentiableAt.hasDerivAt
    have hfxx_x : HasDerivAt (fun y ↦ deriv (f t) y) (deriv (fun y ↦ deriv (f t) y) x) x :=
      hf_xx_hasDeriv.differentiableAt.hasDerivAt
    refine (((hfx_x.const_mul 2).mul hfxx_x).mul_const _).congr_deriv ?_
    ring
  have hV_deriv_t : HasDerivAt (fun s ↦ backwardHeatFlow T (g₂ T) s x)
      ((2 * f t x * deriv (fun s ↦ f s x) t - l₂ * f t x ^ 2) * Real.exp (-(l₂ * t))) t := by
    have hev : (fun s ↦ backwardHeatFlow T (g₂ T) s x) =ᶠ[𝓝 t]
        fun s ↦ f s x ^ 2 * Real.exp (-(l₂ * s)) :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        dsimp only
        rw [← hV_eq hs x]
        dsimp only [g₂]
        rw [div_eq_mul_inv, Real.exp_neg]
    have hft_t : HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t :=
      hf_t_hasDeriv.differentiableAt.hasDerivAt
    have hexp2 : HasDerivAt (fun s ↦ Real.exp (-(l₂ * s)))
        ((-l₂) * Real.exp (-(l₂ * t))) t :=
      ((((hasDerivAt_id t).const_mul l₂).neg).exp).congr_deriv (by simp [mul_comm])
    refine (((hft_t.pow 2).mul hexp2).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have he : Real.exp (-(l₂ * t)) * Real.exp (l₂ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq2 : 2 * f t x * deriv (fun s ↦ f s x) t - l₂ * f t x ^ 2 +
      deriv (f t) x ^ 2 + f t x * deriv (fun y ↦ deriv (f t) y) x = 0 := by
    have hpde := backwardHeatFlow_heat_eq hT hg₂_int ht x
    rw [hV_deriv_t.deriv, hV_deriv_xx.deriv] at hpde
    have hmul := congrArg (· * Real.exp (l₂ * t)) hpde
    simp only [zero_mul, add_mul, mul_assoc, he, mul_one] at hmul
    linarith
  have hkill : 2 * f t x * (deriv (fun s ↦ f s x) t + (1 / 2) * deriv (fun y ↦ deriv (f t) y) x -
      l₁ * f t x) = 0 := by rw [heq1, mul_zero]
  linarith

private lemma martingaleChar_spatial_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) {l₁ l₂ : ℝ}
    (hM₁ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) / Real.exp (l₁ * t)) ℱ P)
    (hM₂ : Martingale (fun (t : ℝ≥0) ω ↦ f t (W t ω) ^ 2 / Real.exp (l₂ * t)) ℱ P) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t → ∀ x : ℝ, f t x = f t 0 * Real.exp (c * x) := by
  obtain ⟨_, _, hpde1⟩ := martingaleChar_pde_sq hW hf_cont hM₁ hM₂ one_pos
  have hnonneg : 0 ≤ l₂ - 2 * l₁ := by
    have hsq := hpde1 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) 0
    have hpos : 0 < f (1 / 2) 0 ^ 2 := sq_pos_of_pos (hf_pos (1 / 2) (by norm_num) 0)
    nlinarith [sq_nonneg (deriv (f (1 / 2)) 0)]
  let c₀ : ℝ := Real.sqrt (l₂ - 2 * l₁)
  have hc₀_sq : c₀ ^ 2 = l₂ - 2 * l₁ := Real.sq_sqrt hnonneg
  let c : ℝ := deriv (f (1 / 2)) 0 / f (1 / 2) 0
  have hderiv_const : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (f t) x = c * f t x := by
    intro t ht x
    let T : ℝ := max t 1 + 1
    have hT : 0 < T := by positivity
    have h1T : 1 < T := by dsimp [T]; linarith [le_max_right t 1]
    have htT : t ∈ Ioo 0 T := ⟨ht, by dsimp [T]; linarith [le_max_left t 1]⟩
    have hhalfT : (1 / 2 : ℝ) ∈ Ioo 0 T := ⟨by norm_num, by linarith⟩
    obtain ⟨_, hf_x_cont, hpdeT⟩ := martingaleChar_pde_sq hW hf_cont hM₁ hM₂ hT
    let S : Set (ℝ × ℝ) := Ioo 0 T ×ˢ univ
    let q : ℝ × ℝ → ℝ := fun p ↦ deriv (f p.1) p.2 / f p.1 p.2
    have hq_dich : ∀ p ∈ S, q p = c₀ ∨ q p = -c₀ := fun p hp ↦ by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, hc₀_sq]
      dsimp only [q]
      rw [div_pow, hpdeT hp.1 p.2,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (hf_pos p.1 hp.1.1.le p.2).ne')]
    have hq_eq : q (t, x) = q (1 / 2, 0) := by
      rcases eq_or_ne c₀ 0 with hc0 | hc0
      · have h1 := hq_dich (t, x) ⟨htT, mem_univ _⟩
        have h2 := hq_dich (1 / 2, 0) ⟨hhalfT, mem_univ _⟩
        simp only [hc0, neg_zero, or_self] at h1 h2
        rw [h1, h2]
      · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hc0)
        have hq_cont : ContinuousOn q S := hf_x_cont.div
          (hf_cont.mono fun p hp ↦ ⟨hp.1.1.le, mem_univ _⟩)
          fun p hp ↦ (hf_pos p.1 hp.1.1.le p.2).ne'
        have hconn : IsPreconnected (q '' S) :=
          (isPreconnected_Ioo.prod isPreconnected_univ).image q hq_cont
        have hsub : q '' S ⊆ Ioi 0 ∪ Iio 0 := by
          rintro _ ⟨p, hp, rfl⟩
          rcases hq_dich p hp with h | h
          · exact Or.inl (h ▸ hc₀_pos)
          · exact Or.inr (h ▸ neg_lt_zero.mpr hc₀_pos)
        have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
          disjoint_left.mpr fun z (hz1 : 0 < z) (hz2 : z < 0) ↦ hz1.asymm hz2
        rcases hconn.subset_or_subset isOpen_Ioi isOpen_Iio hdisj hsub with hpos | hneg
        · have h1 : c₀ = q (t, x) := by
            have hm : q (t, x) ∈ Ioi 0 := hpos ⟨(t, x), ⟨htT, mem_univ _⟩, rfl⟩
            rcases hq_dich (t, x) ⟨htT, mem_univ _⟩ with h | h
            · exact h.symm
            · exact False.elim (not_lt_of_ge (neg_nonpos.mpr hc₀_pos.le) (h ▸ hm))
          have h2 : c₀ = q (1 / 2, 0) := by
            have hm : q (1 / 2, 0) ∈ Ioi 0 := hpos ⟨(1 / 2, 0), ⟨hhalfT, mem_univ _⟩, rfl⟩
            rcases hq_dich (1 / 2, 0) ⟨hhalfT, mem_univ _⟩ with h | h
            · exact h.symm
            · exact False.elim (not_lt_of_ge (neg_nonpos.mpr hc₀_pos.le) (h ▸ hm))
          rw [← h1, ← h2]
        · have h1 : -c₀ = q (t, x) := by
            have hm : q (t, x) ∈ Iio 0 := hneg ⟨(t, x), ⟨htT, mem_univ _⟩, rfl⟩
            rcases hq_dich (t, x) ⟨htT, mem_univ _⟩ with h | h
            · exact False.elim (not_lt_of_ge hc₀_pos.le (h ▸ hm))
            · exact h.symm
          have h2 : -c₀ = q (1 / 2, 0) := by
            have hm : q (1 / 2, 0) ∈ Iio 0 := hneg ⟨(1 / 2, 0), ⟨hhalfT, mem_univ _⟩, rfl⟩
            rcases hq_dich (1 / 2, 0) ⟨hhalfT, mem_univ _⟩ with h | h
            · exact False.elim (not_lt_of_ge hc₀_pos.le (h ▸ hm))
            · exact h.symm
          rw [← h1, ← h2]
    change deriv (f t) x / f t x = c at hq_eq
    exact (div_eq_iff (hf_pos t ht.le x).ne').mp hq_eq
  refine ⟨c, fun t ht x ↦ ?_⟩
  let T : ℝ := t + 1
  have hT : 0 < T := by positivity
  have htT : t ∈ Ioo 0 T := ⟨ht, by dsimp [T]; linarith⟩
  obtain ⟨hf_hasDeriv, _, _⟩ := martingaleChar_pde_sq hW hf_cont hM₁ hM₂ hT
  let k : ℝ → ℝ := fun y ↦ f t y * Real.exp (-(c * y))
  have hk_deriv : ∀ y : ℝ, HasDerivAt k 0 y := fun y ↦ by
    have hfy : HasDerivAt (f t) (c * f t y) y := by
      rw [← hderiv_const t ht y]
      exact hf_hasDeriv htT y
    have hexp : HasDerivAt (fun z ↦ Real.exp (-(c * z))) ((-c) * Real.exp (-(c * y))) y :=
      ((((hasDerivAt_id y).const_mul c).neg).exp).congr_deriv (by simp [mul_comm])
    refine (hfy.mul hexp).congr_deriv ?_
    ring
  have hk_eq := is_const_of_deriv_eq_zero (fun y ↦ (hk_deriv y).differentiableAt)
    (fun y ↦ (hk_deriv y).deriv) x 0
  dsimp only [k] at hk_eq
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at hk_eq
  calc f t x = (f t x * Real.exp (-(c * x))) * Real.exp (c * x) := by
        rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ = f t 0 * Real.exp (c * x) := by rw [hk_eq]

/-- Direct backward heat PDE proof of the martingale characterization: any continuous strictly
positive function `f` on `[0, ∞) × ℝ` with `f 0 0 = 1` satisfying `SatisfiesMartingaleChar`
has the exponential form `f u v = Real.exp (c * v - (c / 2) * u)` for all `u ≥ 0`, `v ∈ ℝ`. -/
theorem theorem_2_d_to_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_00 : f 0 0 = 1)
    (hf_char : SatisfiesMartingaleChar ℱ P W f) :
    ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨l₁, l₂, hM₁, hM₂, hM₃⟩ := hf_char
  obtain ⟨c, hspatial⟩ := martingaleChar_spatial_exp hW hf_cont hf_pos hM₁ hM₂
  have hint_m1 : ∀ t : ℝ≥0, ∫ ω, f t (W t ω) / Real.exp (l₁ * t) ∂P = 1 := fun t ↦ by
    have heq := hM₁.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ, NNReal.coe_zero, mul_zero, Real.exp_zero, div_one] at heq
    rw [← heq]
    have h0 : (fun ω ↦ f 0 (W 0 ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf_00]
    rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hint_m2 : ∀ t : ℝ≥0, ∫ ω, f t (W t ω) ^ 2 / Real.exp (l₂ * t) ∂P = 1 := fun t ↦ by
    have heq := hM₂.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ, NNReal.coe_zero, mul_zero, Real.exp_zero, div_one] at heq
    rw [← heq]
    have h0 : (fun ω ↦ f 0 (W 0 ω) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω, hf_00]
    rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hint_m3 : ∀ t : ℝ≥0, ∫ ω, f (4 * t) (2 * W t ω + t) / Real.exp (l₂ * t) ∂P = 1 :=
    fun t ↦ by
      have heq := hM₃.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
      simp only [setIntegral_univ, NNReal.coe_zero, mul_zero, add_zero, Real.exp_zero, div_one]
        at heq
      rw [← heq]
      have h0 : (fun ω ↦ f 0 (2 * W 0 ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [hω, hf_00]
      rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  let b : ℝ := l₁ - c ^ 2 / 2
  have hpos_form : ∀ t : ℝ, 0 < t → ∀ x : ℝ, f t x = Real.exp (c * x + b * t) := by
    intro t ht x
    let tnn : ℝ≥0 := ⟨t, ht.le⟩
    have htnn : (tnn : ℝ) = t := rfl
    have hm := hint_m1 tnn
    rw [htnn] at hm
    have hfun : (fun ω ↦ f t (W tnn ω) / Real.exp (l₁ * t)) =
        fun ω ↦ (f t 0 / Real.exp (l₁ * t)) * Real.exp (c * W tnn ω) := by
      ext ω
      rw [hspatial t ht (W tnn ω), mul_div_right_comm]
    have hmgf : ∫ ω, Real.exp (c * W tnn ω) ∂P = Real.exp (t * c ^ 2 / 2) := by
      have h := mgf_gaussianReal (hW.hasLaw_eval tnn) c
      rw [htnn] at h
      simpa [mgf, zero_mul, zero_add] using h
    change ∫ ω, f t (W tnn ω) / Real.exp (l₁ * t) ∂P = 1 at hm
    rw [hfun, integral_const_mul, hmgf] at hm
    have hphi : f t 0 = Real.exp (b * t) := by
      have hdiv : f t 0 = Real.exp (l₁ * t) / Real.exp (t * c ^ 2 / 2) := by
        have he1 : Real.exp (l₁ * t) ≠ 0 := (Real.exp_pos _).ne'
        have he2 : Real.exp (t * c ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp at hm ⊢
        linarith
      rw [hdiv, ← Real.exp_sub]
      congr 1
      dsimp [b]
      ring
    rw [hspatial t ht x, hphi, ← Real.exp_add]
    congr 1
    ring
  have h1_mgf : ∫ ω, Real.exp ((2 * c) * W 1 ω) ∂P = Real.exp (2 * c ^ 2) := by
    have hmgf := mgf_gaussianReal (hW.hasLaw_eval 1) (2 * c)
    simpa [mgf] using hmgf.trans (by simp only [NNReal.coe_one]; congr 1; ring)
  have hl₂_a : Real.exp (2 * b - l₂ + 2 * c ^ 2) = 1 := by
    have hm := hint_m2 1
    simp only [NNReal.coe_one, mul_one] at hm
    have hfun : (fun ω ↦ f 1 (W 1 ω) ^ 2 / Real.exp l₂) =
        fun ω ↦ Real.exp (2 * b - l₂) * Real.exp ((2 * c) * W 1 ω) := by
      ext ω
      rw [hpos_form 1 one_pos (W 1 ω), ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul, h1_mgf, ← Real.exp_add] at hm
    exact hm
  have hl₂_b : Real.exp (4 * b + c - l₂ + 2 * c ^ 2) = 1 := by
    have hm := hint_m3 1
    simp only [NNReal.coe_one, mul_one] at hm
    have hfun : (fun ω ↦ f 4 (2 * W 1 ω + 1) / Real.exp l₂) =
        fun ω ↦ Real.exp (4 * b + c - l₂) * Real.exp ((2 * c) * W 1 ω) := by
      ext ω
      rw [hpos_form 4 (by norm_num) (2 * W 1 ω + 1), div_eq_mul_inv, ← Real.exp_neg,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul, h1_mgf, ← Real.exp_add] at hm
    exact hm
  have hb_eq : b = -(c / 2) := by
    have ha := Real.exp_injective (hl₂_a.trans Real.exp_zero.symm)
    have hb := Real.exp_injective (hl₂_b.trans Real.exp_zero.symm)
    linarith
  have hzero_form : ∀ v : ℝ, f 0 v = Real.exp (c * v - (c / 2) * 0) := by
    intro v
    have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), v)) atTop (𝓝 (0, v)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
    have hmem : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1), v) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      .of_forall fun n ↦ mem_prod.mpr ⟨show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity, mem_univ _⟩
    have hlim_f : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1)) v) atTop (𝓝 (f 0 v)) :=
      (hf_cont (0, v) ⟨le_rfl, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend hmem)
    have hlim_e : Tendsto (fun n : ℕ ↦ Real.exp (c * v - (c / 2) * (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (Real.exp (c * v - (c / 2) * 0))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    refine tendsto_nhds_unique hlim_f (hlim_e.congr fun n ↦ ?_)
    rw [hpos_form _ (by positivity) v, hb_eq]
    congr 1
    ring
  refine ⟨c, fun u hu v ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact hzero_form v
  · rw [hpos_form u hpos v, hb_eq]
    congr 1
    ring

/-- **Martingale characterization equivalence**: for continuous strictly positive functions on
`[0, ∞) × ℝ`, the semimartingale functional equation on `𝒮`, the elementary Brownian integral
functional equation on `ℳ^W(I)`, the exponential form `Real.exp (c * v - (c / 2) * u)`, and
`f 0 0 = 1` together with `SatisfiesMartingaleChar` are all equivalent. -/
theorem theorem_2_tfae {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (f : ℝ → ℝ → ℝ) :
    List.TFAE
      [ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
          (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ SatisfiesLobSemimartingale ℱ P f,
        ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
          (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ SatisfiesLobElementary hW f,
        ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u),
        ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
          (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ f 0 0 = 1 ∧ SatisfiesMartingaleChar ℱ P W f] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  tfae_have 1 → 2 := fun ⟨hcont, hpos, hlob⟩ ↦ ⟨hcont, hpos, theorem_1_a_to_b hW hc hlob⟩
  tfae_have 2 → 4 := by
    rintro ⟨hcont, hpos, hlob⟩
    have hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1) := by
      classical
      let S : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.univ
      have hS : MeasurableSet S := (isClosed_Ici.prod isClosed_univ).measurableSet
      have hpw : Measurable (S.piecewise (Function.uncurry f) 1) :=
        hcont.measurable_piecewise continuousOn_const hS
      have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1) =
          S.piecewise (Function.uncurry f) 1 := by
        ext ⟨u, v⟩; simp [S, Set.piecewise]
      rw [heq]
      exact hpw
    obtain ⟨_, hf00, _, _⟩ := theorem_1_measurable_b'_to_c' hW hc hf_meas hpos hlob
    obtain ⟨l₁, l₂, _, _, _, _, hM₁, hM₂, hM₃⟩ :=
      proposition_2_ii hW hc hf_meas hpos hlob
    exact ⟨hcont, hpos, hf00, l₁, l₂, hM₁, hM₂, hM₃⟩
  tfae_have 4 → 3 := fun ⟨hcont, hpos, hf00, hchar⟩ ↦
    theorem_2_d_to_c hW hcont hpos hf00 hchar
  tfae_have 3 → 1 := ((theorem_1_continuous_tfae hW hc f).out 3 1).mp
  tfae_finish

end Theorem2

end Papers.arxiv_2112_14189

end
