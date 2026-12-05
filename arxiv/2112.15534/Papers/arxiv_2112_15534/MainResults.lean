module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Or Zuk, "A phase transition
   for the probability of being a maximum among random vectors with general iid coordinates",
   arXiv:2112.15534, https://arxiv.org/abs/2112.15534. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2112_15534.BernoulliCase
public import Papers.arxiv_2112_15534.ParetoFront
public import Papers.arxiv_2112_15534.PhaseTransition
public import Papers.arxiv_2112_15534.SurvivalGamma

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Extended Ferguson Law, Phase Transition Theorems, and Boundary Witnesses

This module completes the formalization of Section 4, Theorem 1, Corollary 1, and Initial
Observation 2 of Section 2.2 in Royi Jacobovic and Or Zuk's preprint *A phase transition for the
probability of being a maximum among random vectors with general iid coordinates*
(`arXiv:2112.15534v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2112.15534».ae_tendsto_maxDomRunLength_div_log`:
  the extended Ferguson limit `maxDomRunLength X n ω / Real.log n → (gammaConst μ)⁻¹` almost
  surely as `n → ∞` for any non-Dirac real probability law `μ`.
* `Papers.«arxiv-2112.15534».ae_tendsto_paretoIndicator_one_of_liminf_gt` and
  `Papers.«arxiv-2112.15534».ae_tendsto_paretoIndicator_zero_of_limsup_lt` (Theorem 1):
  almost-sure `0`-`1` phase transition of `1_{randomParetoSet X (k n) n}(0)` around threshold
  `k n ~ (gammaConst μ)⁻¹ * Real.log n`.
* `Papers.«arxiv-2112.15534».tendsto_paretoProb_one_of_liminf_gt` and
  `Papers.«arxiv-2112.15534».tendsto_paretoProb_zero_of_limsup_lt` (Corollary 1):
  convergence in probability `paretoProb μ (k n) n → 1` (resp. `0`) above (resp. below) the
  threshold.
* `Papers.«arxiv-2112.15534».ae_tendsto_paretoIndicator_one_of_fixed_n` (Initial Observation 2):
  for fixed `n ≥ 1`, `1_{randomParetoSet X k n}(0) → 1` almost surely as `k → ∞` whenever `n = 1`
  or `μ` is non-Dirac.
* Counterexamples and boundary sanity-check witnesses: `survivalFun_survivalInv_bernoulli_gt`,
  `paretoProb_dirac_of_two_le`, `ae_tendsto_paretoIndicator_dirac_zero`,
  `maxDomRunLength_eq_not_mem_randomParetoSet`, and `reversed_runLength_lt_not_mem_randomParetoSet`.

## Source correspondence

`ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`):
* Section 2.2, item 2: `ae_tendsto_paretoIndicator_one_of_fixed_n`.
* Theorem 1 (Section 2.3): `ae_tendsto_paretoIndicator_one_of_liminf_gt`,
  `ae_tendsto_paretoIndicator_zero_of_limsup_lt`.
* Corollary 1 (Section 2.3): `tendsto_paretoProb_one_of_liminf_gt`,
  `tendsto_paretoProb_zero_of_limsup_lt`.
* Section 4 (extended Ferguson limit): `ae_tendsto_maxDomRunLength_div_log`.

## Formalization notes

See `README.md#formalization-notes` for statement qualifications (atom behavior of `S(S⁻¹(y))` and
Dirac degeneracy `γ = 0`) and the concrete counterexample witnesses
`survivalFun_survivalInv_bernoulli_gt`, `paretoProb_dirac_of_two_le`, and
`ae_tendsto_paretoIndicator_dirac_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2112_15534

/-! ### 1. Extended Ferguson Limit (`maxDomRunLength / log n → γ⁻¹`) -/

section ExtendedFerguson

private abbrev ArraySpace := ℕ × ℕ → ℝ

private def arrayMeasure (μ : Measure ℝ) : Measure ArraySpace :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ μ

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (arrayMeasure μ) := by
  dsimp only [arrayMeasure]; infer_instance

private def XCanArray (i j : ℕ) (x : ArraySpace) : ℝ := x (i, j)

private theorem arraySpace_ae_of_prod {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure ℝ)
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    {p : ArraySpace → Prop} (h : ∀ᵐ z ∂((arrayMeasure μ).prod Q), p z.1) :
    ∀ᵐ x ∂(arrayMeasure μ), p x := by
  have heq : {x : ArraySpace | ¬ p x} ×ˢ (univ : Set Ω') = {z : ArraySpace × Ω' | ¬ p z.1} := by
    ext ⟨x, y⟩; simp
  have hnull : ((arrayMeasure μ).prod Q) ({x : ArraySpace | ¬ p x} ×ˢ univ) = 0 := by
    rw [heq]; exact ae_iff.mp h
  rw [Measure.prod_prod, measure_univ, mul_one] at hnull
  exact ae_iff.mpr hnull

private theorem canon_ae_lower_maxDomRunLength (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(arrayMeasure μ), ∀ᶠ n : ℕ in atTop,
      ((gammaConst μ)⁻¹ - δ) * Real.log n < (maxDomRunLength XCanArray n x : ℝ) := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  have hγinv_pos : 0 < (gammaConst μ)⁻¹ := inv_pos.mpr hγ
  let M : ℝ := max ((gammaConst μ)⁻¹ - δ / 2) ((gammaConst μ)⁻¹ / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (half_pos hγinv_pos) (le_max_right _ _)
  have hM_lt : M < (gammaConst μ)⁻¹ :=
    max_lt (sub_lt_self _ (half_pos hδ)) (half_lt_self hγinv_pos)
  have hM_gt : (gammaConst μ)⁻¹ - δ < M :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hM_pos
  have ht_gt : gammaConst μ < t := by
    rw [← inv_inv (gammaConst μ)]
    exact inv_strictAnti₀ hM_pos hM_lt
  let q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
  let α : unitInterval := ⟨1 - q, sub_nonneg.mpr hq1.le, sub_le_self 1 hq0.le⟩
  have hα0 : 0 < (α : ℝ) := sub_pos.mpr hq1
  have hα1 : (α : ℝ) < 1 := sub_lt_self 1 hq0
  have hgap : 1 - (α : ℝ) < Real.exp (-gammaConst μ) := by
    change 1 - (1 - q) < Real.exp (-gammaConst μ)
    rw [sub_sub_cancel]
    exact Real.exp_lt_exp.mpr (neg_lt_neg ht_gt)
  have hlim_eq : -(Real.log (1 - (α : ℝ)))⁻¹ = M := by
    change -(Real.log (1 - (1 - q)))⁻¹ = M
    rw [sub_sub_cancel, Real.log_exp, inv_neg, neg_neg]
    exact inv_inv M
  let X' : ℕ → ℕ → ArraySpace × (ℕ → ℕ) → ℝ := fun i j z ↦ z.1 (i, j)
  let G' : ℕ → ArraySpace × (ℕ → ℕ) → ℕ := fun i z ↦ z.2 i
  have hlaw_fst : HasLaw (fun z : ArraySpace × (ℕ → ℕ) ↦ z.1) (arrayMeasure μ)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    measurePreserving_fst.hasLaw
  have hlaw_snd : HasLaw (fun z : ArraySpace × (ℕ → ℕ) ↦ z.2)
      (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    measurePreserving_snd.hasLaw
  have hX' : ∀ i j, HasLaw (X' i j) μ
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    fun i j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) (i, j)).hasLaw.comp hlaw_fst
  have hG' : ∀ i, HasLaw (G' i) (geometricMeasure α)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ geometricMeasure α) i).hasLaw.comp
      hlaw_snd
  have hiidX' : iIndepFun (fun p : ℕ × ℕ ↦ X' p.1 p.2)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun p : ℕ × ℕ ↦ hX' p.1 p.2)
      hlaw_fst.aemeasurable).mpr hlaw_fst
  have hiidG' : iIndepFun G'
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hG' hlaw_snd.aemeasurable).mpr hlaw_snd
  have hindepXG' : IndepFun (fun z (p : ℕ × ℕ) ↦ X' p.1 p.2 z) (fun z i ↦ G' i z)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  obtain ⟨N, -, hN⟩ := exists_ae_maxGeom_le_maxDomRunLength hnd hiidX' hX' hα0 hα1 hiidG' hG'
    hindepXG' hgap
  have hferg := tendsto_maxGeom_div_log_ae hα0 hα1 hiidG' hG'
  rw [hlim_eq] at hferg
  refine arraySpace_ae_of_prod μ (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α) ?_
  filter_upwards [hN, hferg] with z hzN hz_lim
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      ((gammaConst μ)⁻¹ - δ) < (maxGeom G' n z : ℝ) / Real.log n :=
    hz_lim.eventually (eventually_gt_nhds hM_gt)
  filter_upwards [hev_lt, eventually_ge_atTop (max (N z) 2)] with n hn_lt hn
  have hn2 : 2 ≤ n := (le_max_right (N z) 2).trans hn
  have hnN : N z ≤ n := (le_max_left (N z) 2).trans hn
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul_lt : ((gammaConst μ)⁻¹ - δ) * Real.log n < (maxGeom G' n z : ℝ) :=
    (lt_div_iff₀ hlogn).mp hn_lt
  exact hmul_lt.trans_le (Nat.cast_le.mpr (hzN n hnN))

private theorem canon_ae_upper_maxDomRunLength (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(arrayMeasure μ), ∀ᶠ n : ℕ in atTop,
      (maxDomRunLength XCanArray n x : ℝ) < ((gammaConst μ)⁻¹ + δ) * Real.log n := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  have hγinv_pos : 0 < (gammaConst μ)⁻¹ := inv_pos.mpr hγ
  let M : ℝ := (gammaConst μ)⁻¹ + δ / 2
  have hM_pos : 0 < M := add_pos hγinv_pos (half_pos hδ)
  have hM_gt : (gammaConst μ)⁻¹ < M := lt_add_of_pos_right _ (half_pos hδ)
  have hM_lt : M < (gammaConst μ)⁻¹ + δ := by dsimp only [M]; linarith
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hM_pos
  have ht_lt : t < gammaConst μ := by
    rw [← inv_inv (gammaConst μ)]
    exact inv_strictAnti₀ hγinv_pos hM_gt
  let q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
  let α : unitInterval := ⟨1 - q, sub_nonneg.mpr hq1.le, sub_le_self 1 hq0.le⟩
  have hα0 : 0 < (α : ℝ) := sub_pos.mpr hq1
  have hα1 : (α : ℝ) < 1 := sub_lt_self 1 hq0
  have hgap : Real.exp (-gammaConst μ) < 1 - (α : ℝ) := by
    change Real.exp (-gammaConst μ) < 1 - (1 - q)
    rw [sub_sub_cancel]
    exact Real.exp_lt_exp.mpr (neg_lt_neg ht_lt)
  have hlim_eq : -(Real.log (1 - (α : ℝ)))⁻¹ = M := by
    change -(Real.log (1 - (1 - q)))⁻¹ = M
    rw [sub_sub_cancel, Real.log_exp, inv_neg, neg_neg]
    exact inv_inv M
  let X' : ℕ → ℕ → ArraySpace × (ℕ → ℕ) → ℝ := fun i j z ↦ z.1 (i, j)
  let G' : ℕ → ArraySpace × (ℕ → ℕ) → ℕ := fun i z ↦ z.2 i
  have hlaw_fst : HasLaw (fun z : ArraySpace × (ℕ → ℕ) ↦ z.1) (arrayMeasure μ)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    measurePreserving_fst.hasLaw
  have hlaw_snd : HasLaw (fun z : ArraySpace × (ℕ → ℕ) ↦ z.2)
      (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    measurePreserving_snd.hasLaw
  have hX' : ∀ i j, HasLaw (X' i j) μ
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    fun i j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) (i, j)).hasLaw.comp hlaw_fst
  have hG' : ∀ i, HasLaw (G' i) (geometricMeasure α)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ geometricMeasure α) i).hasLaw.comp
      hlaw_snd
  have hiidX' : iIndepFun (fun p : ℕ × ℕ ↦ X' p.1 p.2)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun p : ℕ × ℕ ↦ hX' p.1 p.2)
      hlaw_fst.aemeasurable).mpr hlaw_fst
  have hiidG' : iIndepFun G'
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hG' hlaw_snd.aemeasurable).mpr hlaw_snd
  have hindepXG' : IndepFun (fun z (p : ℕ × ℕ) ↦ X' p.1 p.2 z) (fun z i ↦ G' i z)
      ((arrayMeasure μ).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α)) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  obtain ⟨N, -, hN⟩ := exists_ae_maxDomRunLength_le_maxGeom hnd hiidX' hX' hα0 hα1 hiidG' hG'
    hindepXG' hgap
  have hferg := tendsto_maxGeom_div_log_ae hα0 hα1 hiidG' hG'
  rw [hlim_eq] at hferg
  refine arraySpace_ae_of_prod μ (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure α) ?_
  filter_upwards [hN, hferg] with z hzN hz_lim
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      (maxGeom G' n z : ℝ) / Real.log n < (gammaConst μ)⁻¹ + δ :=
    hz_lim.eventually (eventually_lt_nhds hM_lt)
  filter_upwards [hev_lt, eventually_ge_atTop (max (N z) 2)] with n hn_lt hn
  have hn2 : 2 ≤ n := (le_max_right (N z) 2).trans hn
  have hnN : N z ≤ n := (le_max_left (N z) 2).trans hn
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul_lt : (maxGeom G' n z : ℝ) < ((gammaConst μ)⁻¹ + δ) * Real.log n :=
    (div_lt_iff₀ hlogn).mp hn_lt
  exact (Nat.cast_le.mpr (hzN n hnN)).trans_lt hmul_lt

private theorem canon_ae_tendsto_maxDomRunLength_div_log (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) :
    ∀ᵐ x ∂(arrayMeasure μ),
      Tendsto (fun n : ℕ ↦ (maxDomRunLength XCanArray n x : ℝ) / Real.log n)
        atTop (𝓝 (gammaConst μ)⁻¹) := by
  have hlo : ∀ᵐ x ∂(arrayMeasure μ), ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ((gammaConst μ)⁻¹ - 1 / ((k : ℝ) + 1)) * Real.log n <
        (maxDomRunLength XCanArray n x : ℝ) :=
    ae_all_iff.mpr fun k ↦ canon_ae_lower_maxDomRunLength μ hnd (by positivity)
  have hhi : ∀ᵐ x ∂(arrayMeasure μ), ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (maxDomRunLength XCanArray n x : ℝ) <
        ((gammaConst μ)⁻¹ + 1 / ((k : ℝ) + 1)) * Real.log n :=
    ae_all_iff.mpr fun k ↦ canon_ae_upper_maxDomRunLength μ hnd (by positivity)
  filter_upwards [hlo, hhi] with x hx_lo hx_hi
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and ((hx_lo k).and (hx_hi k)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, h_gt, h_lt⟩ := hN n hn
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (gammaConst μ)⁻¹ - 1 / ((k : ℝ) + 1) <
      (maxDomRunLength XCanArray n x : ℝ) / Real.log n := (lt_div_iff₀ hlogn).mpr h_gt
  have h2 : (maxDomRunLength XCanArray n x : ℝ) / Real.log n <
      (gammaConst μ)⁻¹ + 1 / ((k : ℝ) + 1) := (div_lt_iff₀ hlogn).mpr h_lt
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Extended Ferguson limit**: for any doubly indexed i.i.d. array `X` with non-Dirac marginal
law `μ`, `maxDomRunLength X n ω / Real.log n → (gammaConst μ)⁻¹` almost surely as `n → ∞`. -/
theorem ae_tendsto_maxDomRunLength_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c)
    {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (maxDomRunLength X n ω : ℝ) / Real.log n)
      atTop (𝓝 (gammaConst μ)⁻¹) := by
  let Φ : Ω → ArraySpace := fun ω p ↦ X p.1 p.2 ω
  have hΦ : HasLaw Φ (arrayMeasure μ) P :=
    hiid.hasLaw_infinitePi (fun p : ℕ × ℕ ↦ hX p.1 p.2)
      (aemeasurable_pi_iff.mpr fun p ↦ (hX p.1 p.2).aemeasurable)
  let Φ_mk : Ω → ArraySpace := hΦ.aemeasurable.mk Φ
  have hΦ_ae : Φ =ᵐ[P] Φ_mk := hΦ.aemeasurable.ae_eq_mk
  have hΦ_mp : MeasurePreserving Φ_mk P (arrayMeasure μ) :=
    ⟨hΦ.aemeasurable.measurable_mk, by rw [Measure.map_congr hΦ_ae.symm, hΦ.map_eq]⟩
  filter_upwards [hΦ_ae,
    hΦ_mp.quasiMeasurePreserving.ae (canon_ae_tendsto_maxDomRunLength_div_log μ hnd)] with
    ω hω_eq hω_can
  have hmax_eq : ∀ n : ℕ, maxDomRunLength X n ω = maxDomRunLength XCanArray n (Φ_mk ω) :=
    fun n ↦ by
      rw [← hω_eq]
      rfl
  simpa only [hmax_eq] using hω_can

end ExtendedFerguson

/-! ### 2. Main Phase-Transition Theorem (Theorem 1) -/

section MainTheorem

/-- **Theorem 1 (supercritical phase)**: for an i.i.d. array `X` with non-Dirac marginal law `μ`,
if `liminf (k n / log n) > (gammaConst μ)⁻¹`, then the indicator of `0 ∈ randomParetoSet X (k n) n`
converges to `1` almost surely as `n → ∞`. -/
theorem ae_tendsto_paretoIndicator_one_of_liminf_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c)
    {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    {k : ℕ → ℕ}
    (hk : (((gammaConst μ)⁻¹ : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((k n : ℝ) / Real.log n : ℝ) : EReal)) atTop) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ if h : 0 < n then
        (if ⟨0, h⟩ ∈ randomParetoSet X (k n) n ω then (1 : ℝ) else 0) else 0)
      atTop (𝓝 1) := by
  have hγ : 0 < gammaConst μ := (gammaConst_pos_iff_not_dirac μ).mpr hnd
  have hγinv_pos : 0 < (gammaConst μ)⁻¹ := inv_pos.mpr hγ
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hk
  have hr_gt' : (gammaConst μ)⁻¹ < r := EReal.coe_lt_coe_iff.mp hr_gt
  have hr_pos : 0 < r := hγinv_pos.trans hr_gt'
  have hev_k : ∀ᶠ n : ℕ in atTop, r < (k n : ℝ) / Real.log n := by
    refine (eventually_lt_of_lt_liminf hr_lt).mono fun n hn ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hn
  filter_upwards [ae_exists_lt_of_not_dirac hnd hiid hX,
    ae_tendsto_maxDomRunLength_div_log hnd hiid hX] with ω hfin hlim
  have hev_dom : ∀ᶠ n : ℕ in atTop, (maxDomRunLength X n ω : ℝ) / Real.log n < r :=
    hlim.eventually (eventually_lt_nhds hr_gt')
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_k, hev_dom, eventually_ge_atTop 2] with n hkn hdom hn2
  have hn0 : 0 < n := by omega
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (maxDomRunLength X n ω : ℝ) < r * Real.log n := (div_lt_iff₀ hlogn).mp hdom
  have h2 : r * Real.log n < (k n : ℝ) := (lt_div_iff₀ hlogn).mp hkn
  have hk_pos : 0 < k n := by
    have h0k : (0 : ℝ) < (k n : ℝ) := (mul_pos hr_pos hlogn).trans h2
    exact Nat.cast_pos.mp h0k
  have hmax_lt : maxDomRunLength X n ω < k n := Nat.cast_lt.mp (h1.trans h2)
  have hmem : ⟨0, hn0⟩ ∈ randomParetoSet X (k n) n ω :=
    (mem_randomParetoSet_zero_iff_maxDomRunLength_lt X hk_pos hn0 ω
      fun i hi ↦ hfin i (Finset.mem_Ico.mp hi).1).mpr hmax_lt
  simp [hn0, hmem]

/-- **Theorem 1 (subcritical phase)**: for an i.i.d. array `X` with non-Dirac marginal law `μ`,
if `limsup (k n / log n) < (gammaConst μ)⁻¹`, then the indicator of
`0 ∈ randomParetoSet X (k n) n` converges to `0` almost surely as `n → ∞`. -/
theorem ae_tendsto_paretoIndicator_zero_of_limsup_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c)
    {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    {k : ℕ → ℕ}
    (hk : Filter.limsup (fun n : ℕ ↦ (((k n : ℝ) / Real.log n : ℝ) : EReal)) atTop <
      (((gammaConst μ)⁻¹ : ℝ) : EReal)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ if h : 0 < n then
        (if ⟨0, h⟩ ∈ randomParetoSet X (k n) n ω then (1 : ℝ) else 0) else 0)
      atTop (𝓝 0) := by
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hk
  have hr_lt' : r < (gammaConst μ)⁻¹ := EReal.coe_lt_coe_iff.mp hr_lt
  have hev_k : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / Real.log n < r := by
    refine (eventually_lt_of_limsup_lt hr_gt).mono fun n hn ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hn
  filter_upwards [ae_exists_lt_of_not_dirac hnd hiid hX,
    ae_tendsto_maxDomRunLength_div_log hnd hiid hX] with ω hfin hlim
  have hev_dom : ∀ᶠ n : ℕ in atTop, r < (maxDomRunLength X n ω : ℝ) / Real.log n :=
    hlim.eventually (eventually_gt_nhds hr_lt')
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_k, hev_dom, eventually_ge_atTop 2] with n hkn hdom hn2
  have hn0 : 0 < n := by omega
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (k n : ℝ) < r * Real.log n := (div_lt_iff₀ hlogn).mp hkn
  have h2 : r * Real.log n < (maxDomRunLength X n ω : ℝ) := (lt_div_iff₀ hlogn).mp hdom
  have hk_lt : k n < maxDomRunLength X n ω := Nat.cast_lt.mp (h1.trans h2)
  have hnot : ⟨0, hn0⟩ ∉ randomParetoSet X (k n) n ω := by
    rcases Nat.eq_zero_or_pos (k n) with hk0 | hkpos
    · rw [hk0, mem_randomParetoSet_iff, isParetoMax_def]
      intro hmem
      refine hmem ⟨1, by omega⟩ (by simp [Fin.ext_iff]) fun r ↦ Fin.elim0 r
    · rw [mem_randomParetoSet_zero_iff_maxDomRunLength_lt X hkpos hn0 ω
        fun i hi ↦ hfin i (Finset.mem_Ico.mp hi).1]
      omega
  simp [hn0, hnot]

end MainTheorem

/-! ### 3. Corollary 1 (`paretoProb` Limit) and Initial Observation 2 -/

section CorollaryAndInitialObs

/-- **Corollary 1 (supercritical probability limit)**: for any non-Dirac probability measure `μ` on
`ℝ`, if `liminf (k n / log n) > (gammaConst μ)⁻¹`, then `paretoProb μ (k n) n → 1` as `n → ∞`. -/
theorem tendsto_paretoProb_one_of_liminf_gt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {k : ℕ → ℕ}
    (hk : (((gammaConst μ)⁻¹ : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((k n : ℝ) / Real.log n : ℝ) : EReal)) atTop) :
    Tendsto (fun n : ℕ ↦ paretoProb μ (k n) n) atTop (𝓝 1) := by
  let hiid : iIndepFun (fun p : ℕ × ℕ ↦ XCanArray p.1 p.2) (arrayMeasure μ) :=
    iIndepFun_infinitePi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ measurable_id
  let hX : ∀ i j, HasLaw (XCanArray i j) μ (arrayMeasure μ) := fun i j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) (i, j)).hasLaw
  let f : ℕ → ArraySpace → ℝ := fun n x ↦
    if h : 0 < n then (if ⟨0, h⟩ ∈ randomParetoSet XCanArray (k n) n x then (1 : ℝ) else 0)
    else 0
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    dsimp only [f]
    split_ifs with hn
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_mem_randomParetoSet
        (fun a b ↦ measurable_pi_apply (a, b)) (k n) n ⟨0, hn⟩
    · exact measurable_const
  have hae := ae_tendsto_paretoIndicator_one_of_liminf_gt hnd hiid hX hk
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : ArraySpace, f n x ∂(arrayMeasure μ)) atTop
      (𝓝 (∫ _ : ArraySpace, (1 : ℝ) ∂(arrayMeasure μ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const 1) (fun n ↦ ?_) hae
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [f]
    split_ifs <;> norm_num
  rw [integral_const, smul_eq_mul, probReal_univ, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < n := hn
  have hm : MeasurableSet {x : ArraySpace | ⟨0, hn0⟩ ∈ randomParetoSet XCanArray (k n) n x} :=
    measurableSet_mem_randomParetoSet (fun a b ↦ measurable_pi_apply (a, b)) (k n) n ⟨0, hn0⟩
  have hfeq : f n = {x : ArraySpace | ⟨0, hn0⟩ ∈ randomParetoSet XCanArray (k n) n x}.indicator
      (1 : ArraySpace → ℝ) := by
    ext x
    simp only [f, dite_eq_left hn0, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  rw [hfeq, integral_indicator_one hm, probReal_zero_mem_randomParetoSet_eq hiid hX (k n) hn0]

/-- **Corollary 1 (subcritical probability limit)**: for any non-Dirac probability measure `μ` on
`ℝ`, if `limsup (k n / log n) < (gammaConst μ)⁻¹`, then `paretoProb μ (k n) n → 0` as `n → ∞`. -/
theorem tendsto_paretoProb_zero_of_limsup_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ¬ ∃ c : ℝ, μ = Measure.dirac c) {k : ℕ → ℕ}
    (hk : Filter.limsup (fun n : ℕ ↦ (((k n : ℝ) / Real.log n : ℝ) : EReal)) atTop <
      (((gammaConst μ)⁻¹ : ℝ) : EReal)) :
    Tendsto (fun n : ℕ ↦ paretoProb μ (k n) n) atTop (𝓝 0) := by
  let hiid : iIndepFun (fun p : ℕ × ℕ ↦ XCanArray p.1 p.2) (arrayMeasure μ) :=
    iIndepFun_infinitePi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ measurable_id
  let hX : ∀ i j, HasLaw (XCanArray i j) μ (arrayMeasure μ) := fun i j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) (i, j)).hasLaw
  let f : ℕ → ArraySpace → ℝ := fun n x ↦
    if h : 0 < n then (if ⟨0, h⟩ ∈ randomParetoSet XCanArray (k n) n x then (1 : ℝ) else 0)
    else 0
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    dsimp only [f]
    split_ifs with hn
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_mem_randomParetoSet
        (fun a b ↦ measurable_pi_apply (a, b)) (k n) n ⟨0, hn⟩
    · exact measurable_const
  have hae := ae_tendsto_paretoIndicator_zero_of_limsup_lt hnd hiid hX hk
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : ArraySpace, f n x ∂(arrayMeasure μ)) atTop
      (𝓝 (∫ _ : ArraySpace, (0 : ℝ) ∂(arrayMeasure μ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const 1) (fun n ↦ ?_) hae
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [f]
    split_ifs <;> norm_num
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < n := hn
  have hm : MeasurableSet {x : ArraySpace | ⟨0, hn0⟩ ∈ randomParetoSet XCanArray (k n) n x} :=
    measurableSet_mem_randomParetoSet (fun a b ↦ measurable_pi_apply (a, b)) (k n) n ⟨0, hn0⟩
  have hfeq : f n = {x : ArraySpace | ⟨0, hn0⟩ ∈ randomParetoSet XCanArray (k n) n x}.indicator
      (1 : ArraySpace → ℝ) := by
    ext x
    simp only [f, dite_eq_left hn0, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  rw [hfeq, integral_indicator_one hm, probReal_zero_mem_randomParetoSet_eq hiid hX (k n) hn0]

/-- **Initial observation 2 (fixed sample size `n`)**: for fixed `1 ≤ n`, the indicator of
`0 ∈ randomParetoSet X k n` converges to `1` almost surely as `k → ∞`, unconditionally when `n = 1`
and for any non-Dirac real probability law `μ` when `n ≥ 2`. -/
theorem ae_tendsto_paretoIndicator_one_of_fixed_n
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P) (hX : ∀ i j, HasLaw (X i j) μ P)
    {n : ℕ} (hn : 0 < n) (hnd : n = 1 ∨ ¬ ∃ c : ℝ, μ = Measure.dirac c) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ if ⟨0, hn⟩ ∈ randomParetoSet X k n ω then (1 : ℝ) else 0)
      atTop (𝓝 1) := by
  rcases hnd with rfl | hnd
  · refine ae_of_all P fun ω ↦ tendsto_const_nhds.congr fun k ↦ ?_
    have hmem : ⟨0, hn⟩ ∈ randomParetoSet X k 1 ω := by
      rw [mem_randomParetoSet_iff, isParetoMax_def]
      intro j hj
      exact (hj (Fin.eq_zero j)).elim
    rw [ite_eq_left hmem]
  · filter_upwards [ae_exists_lt_of_not_dirac hnd hiid hX] with ω hfin
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨max (maxDomRunLength X n ω + 1) 1, fun k hk ↦ ?_⟩)
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hlt : maxDomRunLength X n ω < k :=
      Nat.lt_of_succ_le ((le_max_left _ _).trans hk)
    have hmem : ⟨0, hn⟩ ∈ randomParetoSet X k n ω :=
      (mem_randomParetoSet_zero_iff_maxDomRunLength_lt X hk1 hn ω
        fun i hi ↦ hfin i (Finset.mem_Ico.mp hi).1).mpr hlt
    dsimp only
    rw [ite_eq_left hmem]

end CorollaryAndInitialObs

/-! ### 4. Concrete Counterexamples and Boundary Sanity Checks -/

section CounterexamplesAndBoundaryWitnesses

/-- Non-Dirac witness refuting `S(S⁻¹(y)) ≤ y`: for `Ber((1 : ℝ), 0, 1/2)` and `y = 1/4`, we have
`survivalInv μ (1 / 4) = 1` and `survivalFun μ 1 = 1 / 2 > 1 / 4`. -/
theorem survivalFun_survivalInv_bernoulli_gt :
    survivalFun (bernoulliMeasure (1 : ℝ) 0 pHalf)
      (survivalInv (bernoulliMeasure (1 : ℝ) 0 pHalf) (1 / 4)) = 1 / 2 := by
  have hinv : survivalInv (bernoulliMeasure (1 : ℝ) 0 pHalf) (1 / 4) = 1 := by
    rw [survivalInv_apply]
    have hset : {x : ℝ | survivalFun (bernoulliMeasure (1 : ℝ) 0 pHalf) x ≤ 1 / 4} =
        Set.Ioi 1 := by
      ext x
      rw [Set.mem_ofPred_eq, survivalFun_bernoulliMeasure, pHalf_def]
      by_cases hx0 : x ≤ 0
      · rw [ite_eq_left hx0]
        simp only [Set.mem_Ioi, not_lt.mpr (hx0.trans zero_le_one), iff_false, not_le]
        norm_num
      · rw [ite_eq_right hx0]
        by_cases hx1 : x ≤ 1
        · rw [ite_eq_left hx1]
          simp only [Set.mem_Ioi, not_lt.mpr hx1, iff_false, not_le]
          norm_num
        · rw [ite_eq_right hx1]
          simp only [Set.mem_Ioi, not_le.mp hx1, iff_true]
          norm_num
    rw [hset]
    exact csInf_Ioi
  rw [hinv, survivalFun_bernoulliMeasure, pHalf_def]
  norm_num

/-- Dirac witness showing `paretoProb (Measure.dirac c) k n = 0` for all `c : ℝ`, `k : ℕ`, and
`2 ≤ n`. -/
theorem paretoProb_dirac_of_two_le (c : ℝ) (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    paretoProb (Measure.dirac c) k n = 0 := by
  have h0n : 0 < n := by omega
  rw [paretoProb_def, dite_eq_left h0n]
  have hpi : Measure.pi (fun _ : Fin n × Fin k ↦ Measure.dirac c) =
      Measure.dirac (fun _ : Fin n × Fin k ↦ c) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    by_cases hc : ∀ p, c ∈ s p
    · rw [Measure.dirac_apply_of_mem (Set.mem_univ_pi.mpr hc),
        Finset.prod_eq_one fun p _ ↦ Measure.dirac_apply_of_mem (hc p)]
    · push Not at hc
      obtain ⟨p, hp⟩ := hc
      have hnot : (fun _ : Fin n × Fin k ↦ c) ∉ Set.univ.pi s := fun h ↦
        hp (Set.mem_univ_pi.mp h p)
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
        Set.indicator_of_notMem hnot,
        Finset.prod_eq_zero (Finset.mem_univ p)
          (by rw [Measure.dirac_apply' _ (hs p), Set.indicator_of_notMem hp])]
  rw [hpi, measureReal_def, Measure.dirac_apply' _ (measurableSet_mem_paretoSet n k ⟨0, h0n⟩)]
  have hnot : (fun _ : Fin n × Fin k ↦ c) ∉
      {x : Fin n × Fin k → ℝ | ⟨0, h0n⟩ ∈ paretoSet (fun i r ↦ x (i, r))} := by
    simp only [mem_ofPred_eq, paretoSet_const_eq_empty hn (fun _ : Fin k ↦ c),
      Finset.notMem_empty, not_false_eq_true]
  rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-- Dirac counterexample to Initial Observation 2 when `2 ≤ n`: for any array `X` with marginal
laws `Measure.dirac c`, the indicator of `0 ∈ randomParetoSet X k n` converges almost surely to `0`
(not `1`) as `k → ∞`. -/
theorem ae_tendsto_paretoIndicator_dirac_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, HasLaw (X i j) (Measure.dirac c) P) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ if ⟨0, by omega⟩ ∈ randomParetoSet X k n ω then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  have hae : ∀ᵐ ω ∂P, ∀ i j : ℕ, X i j ω = c := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hnull : P {ω | X i j ω ≠ c} = 0 := by
      have hm := (hX i j).measure_eq (p := fun x : ℝ ↦ x ≠ c)
        (measurableSet_singleton c).compl
      rw [hm, show {x : ℝ | x ≠ c} = ({c} : Set ℝ)ᶜ from rfl,
        Measure.dirac_apply' _ (measurableSet_singleton c).compl]
      simp
    exact ae_iff.mpr (by simpa using hnull)
  filter_upwards [hae] with ω hω
  refine tendsto_const_nhds.congr fun k ↦ ?_
  have hconst : (fun (a : Fin n) ↦ vecPrefix X a.1 k ω) = fun _ : Fin n ↦ fun _ : Fin k ↦ c := by
    ext a r
    exact hω a.1 r.1
  have hnot : ⟨0, by omega⟩ ∉ randomParetoSet X k n ω := by
    rw [randomParetoSet_def, hconst, paretoSet_const_eq_empty hn]
    exact Finset.notMem_empty _
  rw [ite_eq_right hnot]

/-- Boundary sanity-check witness illustrating why `mem_randomParetoSet_zero_iff_maxDomRunLength_lt`
uses the strict threshold `maxDomRunLength X n ω < k` (equivalently `≤ k - 1` as in Section 4 of
`ParetoPhaseTransition_Revision02.tex`): for `n = 2`, `k = 1`, and rows `X₀ = (0, 1, 0, ...)`,
`X₁ = (1, 0, 0, ...)`, we have `maxDomRunLength X 2 () = 1`, and index `0` does not belong to
`randomParetoSet X 1 2 ()`. -/
theorem maxDomRunLength_eq_not_mem_randomParetoSet :
    let X : ℕ → ℕ → Unit → ℝ := fun i r _ ↦
      if i = 0 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
    maxDomRunLength X 2 () = 1 ∧ ⟨0, by decide⟩ ∉ randomParetoSet X 1 2 () := by
  intro X
  have hdom1 : domRunLength X 1 () = 1 := by
    have hex : ∃ r : ℕ, X 1 r () < X 0 r () := ⟨1, by simp [X]⟩
    classical
    rw [domRunLength_def, dite_eq_left hex]
    refine le_antisymm (Nat.find_min' hex (by simp [X])) ?_
    rw [Nat.le_find_iff]
    intro r hr
    obtain rfl : r = 0 := by omega
    simp [X]
  have hmax : maxDomRunLength X 2 () = 1 := by
    rw [maxDomRunLength_apply, show Finset.Ico 1 2 = {1} from by decide, Finset.sup_singleton,
      hdom1]
  refine ⟨hmax, ?_⟩
  rw [mem_randomParetoSet_iff, isParetoMax_def]
  intro h
  refine h ⟨1, by decide⟩ (by decide) fun r ↦ ?_
  fin_cases r
  simp [X]

/-- Sign sanity-check witness illustrating why `domRunLength` (matching `G_i^1` in Section 4 of
`ParetoPhaseTransition_Revision02.tex`) uses `X i r < X 0 r` rather than `X 0 r < X i r`:
defining `min {r ≥ 0 : X_{0,r} < X_{i,r}}` on `n = 2`, `k = 1`, `X₀ = (0, 0, ...)`,
`X₁ = (1, 0, ...)` gives `0 < 1`, whereas `0 ∉ randomParetoSet X 1 2 ()`. -/
theorem reversed_runLength_lt_not_mem_randomParetoSet :
    let X : ℕ → ℕ → Unit → ℝ := fun i _ _ ↦ if i = 0 then 0 else 1
    (by classical exact if h : ∃ r : ℕ, X 0 r () < X 1 r () then Nat.find h else 0) = 0 ∧
      ⟨0, by decide⟩ ∉ randomParetoSet X 1 2 () := by
  intro X
  have hex : ∃ r : ℕ, X 0 r () < X 1 r () := ⟨0, by simp [X]⟩
  refine ⟨?_, ?_⟩
  · classical
    rw [dite_eq_left hex, Nat.find_eq_zero]
    simp [X]
  · rw [mem_randomParetoSet_iff, isParetoMax_def]
    intro h
    refine h ⟨1, by decide⟩ (by decide) fun r ↦ ?_
    simp [X]

end CounterexamplesAndBoundaryWitnesses

end Papers.arxiv_2112_15534
