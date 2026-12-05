module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Exponential.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exponential Tail Laws, Frullani Integrals, and Möbius Expectations

## Main declarations

* `Papers.arxiv_2108_03721.expLinearTail_of_nonneg`: closed-form tail probability of a linear
  combination of independent unit-rate exponential random variables at nonnegative thresholds.
* `Papers.arxiv_2108_03721.expLinearTail_of_neg`: closed-form tail probability of a linear
  combination of independent unit-rate exponential random variables at negative thresholds.
* `Papers.arxiv_2108_03721.expLinearTail_zero`: closed-form probability that a linear
  combination of independent unit-rate exponential random variables is nonnegative.
* `Papers.arxiv_2108_03721.integrableOn_sum_exp_div_self` and
  `Papers.arxiv_2108_03721.integral_Ioi_sum_exp_div_self`: integrability and Frullani integral
  for balanced exponential combinations divided by `t`.
* `Papers.arxiv_2108_03721.integrableOn_sum_exp_div_sq` and
  `Papers.arxiv_2108_03721.integral_Ioi_sum_exp_div_sq`: integrability and second-order Frullani
  integral for doubly balanced exponential combinations divided by `t ^ 2`.
* `Papers.arxiv_2108_03721.integral_exp_neg_mul_linear_div_linear` and
  `Papers.arxiv_2108_03721.integral_exp_neg_mul_linear_div_linear_sq`: first and second
  moments of Möbius ratios `a * x / (b * x + c)` under a unit-rate exponential law.

## Source correspondence

* Section IV and Appendix A of the source paper.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2108_03721

/-! ### Lagrange partial-fraction identities -/

private lemma lagrange_sum_pow_div {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    (hv : Set.InjOn v s) (k : ℕ) (hk : k < s.card) :
    ∑ i ∈ s, v i ^ k / ∏ j ∈ s.erase i, (v i - v j) =
      if k = s.card - 1 then 1 else 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hk
  have h := Lagrange.coeff_eq_sum hv hdeg
  rw [Polynomial.coeff_X_pow] at h
  have hsymm : (if s.card - 1 = k then (1 : ℝ) else 0) = if k = s.card - 1 then 1 else 0 := by
    by_cases h1 : k = s.card - 1 <;> simp [h1, eq_comm]
  rw [← hsymm, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]

private lemma lagrange_sum_top_univ {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : Function.Injective c) :
    ∑ i : Fin (n + 1), c i ^ n / ∏ j ∈ Finset.univ.erase i, (c i - c j) = 1 := by
  have h := lagrange_sum_pow_div Finset.univ c hc.injOn n (by simp)
  simpa using h

private lemma erase_castSucc_eq {n : ℕ} (i : Fin (n + 1)) :
    (Finset.univ : Finset (Fin (n + 2))).erase i.castSucc =
      insert (Fin.last (n + 1)) ((Finset.univ.erase i).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_map, Fin.castSuccEmb_apply]
  cases x using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last i).ne']
  | cast k => simp [Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne]

private lemma erase_last_eq {n : ℕ} :
    (Finset.univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)) =
      Finset.univ.map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.castSuccEmb_apply]
  cases x using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last _).ne]
  | cast k => simp [(Fin.castSucc_lt_last k).ne, Fin.castSucc_inj]

private lemma lagrange_step_sum {n : ℕ} (c : Fin (n + 2) → ℝ) (hc : Function.Injective c) :
    let cl := c (Fin.last (n + 1))
    let c' : Fin (n + 1) → ℝ := fun i ↦ c i.castSucc
    ∑ i : Fin (n + 1),
        (c' i ^ n / ∏ j ∈ Finset.univ.erase i, (c' i - c' j)) * (c' i / (c' i - cl)) =
      1 - cl ^ (n + 1) / ∏ j ∈ Finset.univ.erase (Fin.last (n + 1)), (cl - c j) := by
  intro cl c'
  have htop := lagrange_sum_top_univ c hc
  rw [Fin.sum_univ_castSucc] at htop
  have hterm : ∀ i : Fin (n + 1),
      (c' i ^ n / ∏ j ∈ Finset.univ.erase i, (c' i - c' j)) * (c' i / (c' i - cl)) =
        c i.castSucc ^ (n + 1) / ∏ j ∈ Finset.univ.erase i.castSucc, (c i.castSucc - c j) := by
    intro i
    have hprod :
        ∏ j ∈ Finset.univ.erase i.castSucc, (c i.castSucc - c j) =
          (∏ j ∈ Finset.univ.erase i, (c' i - c' j)) * (c' i - cl) := by
      rw [erase_castSucc_eq i, Finset.prod_insert]
      · rw [Finset.prod_map]
        dsimp only [c', cl, Fin.castSuccEmb_apply]
        ring
      · simp only [Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _ hk
        exact (Fin.castSucc_lt_last k).ne hk
    rw [hprod]
    dsimp only [c']
    rw [pow_succ, div_mul_div_comm]
  have hsum_eq :
      ∑ i : Fin (n + 1),
          (c' i ^ n / ∏ j ∈ Finset.univ.erase i, (c' i - c' j)) * (c' i / (c' i - cl)) =
        ∑ i : Fin (n + 1),
          c i.castSucc ^ (n + 1) / ∏ j ∈ Finset.univ.erase i.castSucc, (c i.castSucc - c j) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_eq]
  change _ = 1 - c (Fin.last (n + 1)) ^ (n + 1) /
    ∏ j ∈ Finset.univ.erase (Fin.last (n + 1)), (c (Fin.last (n + 1)) - c j)
  linarith

/-! ### Elementary exponential integrals on intervals and rays -/

private lemma hasDerivAt_exp_neg_linear (s u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(s * x))) (-s * Real.exp (-(s * u))) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ -s * x) (-s * 1) u := (hasDerivAt_id u).const_mul (-s)
  have hd' : HasDerivAt (fun x : ℝ ↦ -(s * x)) (-s) u := by
    simpa [neg_mul, mul_one] using hd
  convert hd'.exp using 1
  ring

private lemma integral_Ioi_exp_neg_one_sub_mul {r a : ℝ} (hr : r < 1) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 - r) * u))) (Ioi a) ∧
      ∫ u in Ioi a, Real.exp (-((1 - r) * u)) =
        Real.exp (-((1 - r) * a)) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 - r) * u))) (Ioi a) := by
    have h0 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := 1 - r)
      (a := max a 0) zero_lt_one h1r (le_max_right a 0)
    simp only [sub_self, Real.rpow_zero, one_mul] at h0
    rcases le_total 0 a with ha | ha
    · simpa [max_eq_left ha] using h0
    · have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 - r) * u))) (Ioc a 0) :=
        ((Continuous.rexp (by fun_prop)).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hu : Ioc a 0 ∪ Ioi 0 = Ioi a := Ioc_union_Ioi_eq_Ioi ha
      rw [← hu]
      exact hcomp.union (by simpa [max_eq_right ha] using h0)
  refine ⟨hint, ?_⟩
  have hderiv : ∀ u ∈ Ici a,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-((1 - r) * x)) / (1 - r))
        (Real.exp (-((1 - r) * u))) u := fun u _ ↦ by
    convert ((hasDerivAt_exp_neg_linear (1 - r) u).neg).div_const (1 - r) using 1
    field_simp [h1r.ne']
  have htend :
      Tendsto (fun x : ℝ ↦ -Real.exp (-((1 - r) * x)) / (1 - r)) atTop (𝓝 0) := by
    have htop : Tendsto (fun x : ℝ ↦ (1 - r) * x) atTop atTop :=
      Tendsto.const_mul_atTop h1r tendsto_id
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
    simpa using (hexp.neg).div_const (1 - r)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hftc]
  ring

private lemma integral_Ioc_exp_neg_one_sub_mul {r b : ℝ} (hb : 0 ≤ b) (hr : r ≠ 1) :
    ∫ u in Ioc 0 b, Real.exp (-((1 - r) * u)) =
      (1 - Real.exp (-((1 - r) * b))) / (1 - r) := by
  rw [← intervalIntegral.integral_of_le hb]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hderiv : ∀ u ∈ uIcc 0 b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-((1 - r) * x)) / (1 - r))
        (Real.exp (-((1 - r) * u))) u := fun u _ ↦ by
    convert ((hasDerivAt_exp_neg_linear (1 - r) u).neg).div_const (1 - r) using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-((1 - r) * u))) volume 0 b :=
    (Continuous.rexp (by fun_prop)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma integral_Ioc_exp_neg {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioc 0 b, Real.exp (-u) = 1 - Real.exp (-b) := by
  simpa using integral_Ioc_exp_neg_one_sub_mul (r := 0) hb zero_ne_one

private lemma integral_Ioi_exp_neg {a : ℝ} :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi a) ∧
      ∫ u in Ioi a, Real.exp (-u) = Real.exp (-a) := by
  simpa using integral_Ioi_exp_neg_one_sub_mul (r := 0) (a := a) zero_lt_one

/-! ### Master Tail Probability of Linear Combinations of Independent Rate-1 Exponentials -/

private lemma measureReal_pi_expMeasure_step {n : ℕ} (c : Fin (n + 2) → ℝ) (t : ℝ) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ expMeasure 1)).real
        {w : Fin (n + 2) → ℝ | t ≤ ∑ i, c i * w i} =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
        (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
          {w' : Fin (n + 1) → ℝ |
            t - c (Fin.last (n + 1)) * u ≤ ∑ i : Fin (n + 1), c i.castSucc * w' i} := by
  let μ : Measure ℝ := expMeasure 1
  let ν : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let S : Set (Fin (n + 2) → ℝ) := {w | t ≤ ∑ i, c i * w i}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))).symm
  have hmp : MeasurePreserving e (μ.prod ν) (Measure.pi (fun _ : Fin (n + 2) ↦ μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) (Fin.last (n + 1))).symm
  have h1 : (Measure.pi (fun _ : Fin (n + 2) ↦ μ)).real S = (μ.prod ν).real (e ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have he_sum : ∀ (u : ℝ) (w' : Fin (n + 1) → ℝ),
      ∑ i : Fin (n + 2), c i * e (u, w') i =
        (∑ i : Fin (n + 1), c i.castSucc * w' i) + c (Fin.last (n + 1)) * u := by
    intro u w'
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin (n + 1), e (u, w') i.castSucc = w' i := by
      intro i
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hlast : e (u, w') (Fin.last (n + 1)) = u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hcast, hlast]
  have hpre : e ⁻¹' S =
      {p : ℝ × (Fin (n + 1) → ℝ) |
        t - c (Fin.last (n + 1)) * p.1 ≤ ∑ i : Fin (n + 1), c i.castSucc * p.2 i} := by
    ext ⟨u, w'⟩
    simp only [mem_preimage, S, Set.mem_ofPred_eq, he_sum u w']
    constructor <;> intro h <;> linarith
  have hprod_meas : MeasurableSet (e ⁻¹' S) := e.measurable hS_meas
  have h2 : (μ.prod ν).real (e ⁻¹' S) = ∫ u, ν.real (Prod.mk u ⁻¹' (e ⁻¹' S)) ∂μ := by
    rw [measureReal_def, Measure.prod_apply hprod_meas]
    have hlt := Measure.ae_measure_lt_top hprod_meas (measure_ne_top (μ.prod ν) _)
    rw [← integral_toReal (measurable_measure_prodMk_left hprod_meas).aemeasurable hlt]
    rfl
  rw [h1, h2, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [one_mul, smul_eq_mul, hpre]
  rfl

private theorem expLinearTail_aux :
    ∀ (n : ℕ) (c : Fin (n + 1) → ℝ), Function.Injective c → (∀ i, c i ≠ 0) →
      (∀ t : ℝ, 0 ≤ t →
        (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
            {w : Fin (n + 1) → ℝ | t ≤ ∑ i, c i * w i} =
          ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < c i),
            (c i ^ n / ∏ j ∈ Finset.univ.erase i, (c i - c j)) * Real.exp (-t / c i)) ∧
      (∀ t : ℝ, t < 0 →
        (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
            {w : Fin (n + 1) → ℝ | t ≤ ∑ i, c i * w i} =
          1 - ∑ i ∈ Finset.univ.filter (fun i ↦ c i < 0),
            (c i ^ n / ∏ j ∈ Finset.univ.erase i, (c i - c j)) * Real.exp (-t / c i)) := by
  intro n
  induction n with
  | zero =>
    intro c _ hc0
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
        (Measure.pi (fun _ : Fin (0 + 1) ↦ expMeasure 1)) (expMeasure 1) :=
      measurePreserving_funUnique (expMeasure 1) (Fin 1)
    have htransfer : ∀ t : ℝ,
        (Measure.pi (fun _ : Fin (0 + 1) ↦ expMeasure 1)).real
            {w : Fin (0 + 1) → ℝ | t ≤ ∑ i, c i * w i} =
          (expMeasure 1).real {x : ℝ | t ≤ c 0 * x} := by
      intro t
      let S : Set ℝ := {x : ℝ | t ≤ c 0 * x}
      have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' S =
          {w : Fin (0 + 1) → ℝ | t ≤ ∑ i, c i * w i} := by
        ext w
        simp [S]
      rw [← hpre, measureReal_def, hmp.measure_preimage hSm.nullMeasurableSet, ← measureReal_def]
    rcases lt_trichotomy (c 0) 0 with hc_neg | hc_eq | hc_pos
    · constructor
      · intro t ht
        rw [htransfer t]
        have hsub : {x : ℝ | t ≤ c 0 * x} ⊆ {x : ℝ | ¬ 0 < x} := fun x (hx : t ≤ c 0 * x) hxpos ↦ by
          have : c 0 * x < 0 := mul_neg_of_neg_of_pos hc_neg hxpos
          linarith
        have hzero : (expMeasure 1).real {x : ℝ | t ≤ c 0 * x} = 0 := by
          rw [measureReal_def,
            measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)),
            ENNReal.toReal_zero]
        have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ 0 < c i)) = ∅ := by
          ext i; fin_cases i; simp [hc_neg.not_gt]
        rw [hzero, hfilt, Finset.sum_empty]
      · intro t ht
        rw [htransfer t]
        have hset : {x : ℝ | t ≤ c 0 * x} = Iic (t / c 0) := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_Iic, le_div_iff_of_neg hc_neg, mul_comm (c 0) x]
        have hpos_div : 0 ≤ t / c 0 := div_nonneg_of_nonpos ht.le hc_neg.le
        rw [hset, ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left hpos_div, one_mul]
        have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ c i < 0)) = {0} := by
          ext i; fin_cases i; simp [hc_neg]
        rw [hfilt, Finset.sum_singleton]
        simp [neg_div]
    · exact False.elim (hc0 0 hc_eq)
    · constructor
      · intro t ht
        rw [htransfer t]
        have hset : {x : ℝ | t ≤ c 0 * x} = Ici (t / c 0) := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_Ici, div_le_iff₀ hc_pos, mul_comm (c 0) x]
        have hpos_div : 0 ≤ t / c 0 := div_nonneg ht hc_pos.le
        have hae : (Ici (t / c 0) : Set ℝ) =ᵐ[expMeasure 1] Ioi (t / c 0) := Ioi_ae_eq_Ici.symm
        rw [hset, measureReal_congr hae, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
          ite_eq_left hpos_div, one_mul]
        have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ 0 < c i)) = {0} := by
          ext i; fin_cases i; simp [hc_pos]
        rw [hfilt, Finset.sum_singleton]
        simp [neg_div]
      · intro t ht
        rw [htransfer t]
        have hsup : Ioi (0 : ℝ) ⊆ {x : ℝ | t ≤ c 0 * x} := fun x hx ↦
          ht.le.trans (mul_nonneg hc_pos.le hx.le)
        have hone : (expMeasure 1).real {x : ℝ | t ≤ c 0 * x} = 1 := by
          apply le_antisymm measureReal_le_one
          have h1 : (expMeasure 1).real (Ioi 0) ≤ (expMeasure 1).real {x : ℝ | t ≤ c 0 * x} :=
            measureReal_mono hsup
          simpa [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos] using h1
        have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ c i < 0)) = ∅ := by
          ext i; fin_cases i; simp [hc_pos.not_gt]
        rw [hone, hfilt, Finset.sum_empty, sub_zero]
  | succ n ih =>
    intro c hcinj hc0
    let cl := c (Fin.last (n + 1))
    let c' : Fin (n + 1) → ℝ := fun i ↦ c i.castSucc
    have hc'inj : Function.Injective c' := fun i j hij ↦ Fin.castSucc_inj.mp (hcinj hij)
    have hc'0 : ∀ i, c' i ≠ 0 := fun i ↦ hc0 i.castSucc
    obtain ⟨ih_nonneg, ih_neg⟩ := ih c' hc'inj hc'0
    let w' : Fin (n + 1) → ℝ := fun i ↦ c' i ^ n / ∏ j ∈ Finset.univ.erase i, (c' i - c' j)
    let w : Fin (n + 2) → ℝ := fun i ↦ c i ^ (n + 1) / ∏ j ∈ Finset.univ.erase i, (c i - c j)
    have hw_rel : ∀ i : Fin (n + 1), w' i * (c' i / (c' i - cl)) = w i.castSucc := by
      intro i
      have hprod :
          ∏ j ∈ Finset.univ.erase i.castSucc, (c i.castSucc - c j) =
            (∏ j ∈ Finset.univ.erase i, (c' i - c' j)) * (c' i - cl) := by
        rw [erase_castSucc_eq i, Finset.prod_insert]
        · rw [Finset.prod_map]
          dsimp only [c', cl, Fin.castSuccEmb_apply]
          ring
        · simp only [Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _ hk
          exact (Fin.castSucc_lt_last k).ne hk
      dsimp only [w', w, c']
      rw [hprod, pow_succ, div_mul_div_comm]
    have hlag : ∑ i : Fin (n + 1), w' i * (c' i / (c' i - cl)) = 1 - w (Fin.last (n + 1)) := by
      simpa [w', w, c', cl] using lagrange_step_sum c hcinj
    have hcl_ne : ∀ i : Fin (n + 1), c' i ≠ cl := fun i h ↦
      (Fin.castSucc_lt_last i).ne (hcinj h)
    have hcl0 : cl ≠ 0 := hc0 (Fin.last (n + 1))
    let Spos' := Finset.univ.filter (fun i : Fin (n + 1) ↦ 0 < c' i)
    let Sneg' := Finset.univ.filter (fun i : Fin (n + 1) ↦ c' i < 0)
    have hS_part : ∀ g : Fin (n + 1) → ℝ,
        ∑ i ∈ Spos', g i + ∑ i ∈ Sneg', g i = ∑ i : Fin (n + 1), g i := by
      intro g
      have hdisj : Disjoint Spos' Sneg' := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; linarith
      have hunion : Spos' ∪ Sneg' = Finset.univ := by
        ext i
        simp only [Spos', Sneg', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_trichotomy (c' i) 0 with h | h | h
        · exact iff_of_true (Or.inr h) trivial
        · exact False.elim (hc'0 i h)
        · exact iff_of_true (Or.inl h) trivial
      rw [← Finset.sum_union hdisj, hunion]
    have hsum_w : ∑ i ∈ Spos', w i.castSucc + ∑ i ∈ Sneg', w i.castSucc =
        1 - w (Fin.last (n + 1)) := by
      rw [hS_part (fun i ↦ w i.castSucc), ← hlag]
      exact Finset.sum_congr rfl fun i _ ↦ (hw_rel i).symm
    have hexp_split : ∀ (a t u : ℝ), a ≠ 0 →
        Real.exp (-u) * Real.exp (-(t - cl * u) / a) =
          Real.exp (-t / a) * Real.exp (-((1 - cl / a) * u)) := by
      intro a t u ha
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [ha]
      ring
    have h1_div_one_sub : ∀ {a : ℝ}, a ≠ 0 → a ≠ cl → (1 - cl / a)⁻¹ = a / (a - cl) := by
      intro a ha hacl
      have hsub : a - cl ≠ 0 := sub_ne_zero.mpr hacl
      field_simp [ha, hsub]
    rcases lt_or_gt_of_ne hcl0 with hcl_neg | hcl_pos
    · -- Case 1: cl < 0
      constructor
      · -- Subcase 1a: cl < 0 and 0 ≤ t
        intro t ht
        rw [measureReal_pi_expMeasure_step]
        have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
            (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
              {w'' | t - cl * u ≤ ∑ i, c' i * w'' i} =
          ∫ u in Ioi (0 : ℝ), ∑ i ∈ Spos',
            (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have htu : 0 ≤ t - cl * u := by
            have : cl * u < 0 := mul_neg_of_neg_of_pos hcl_neg hu
            linarith
          rw [ih_nonneg (t - cl * u) htu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          calc Real.exp (-u) * (w' i * Real.exp (-(t - cl * u) / c' i))
              = w' i * (Real.exp (-u) * Real.exp (-(t - cl * u) / c' i)) := by ring
            _ = w' i * (Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * u))) := by
                  rw [hexp_split (c' i) t u hci.ne']
            _ = (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)) := by ring
        rw [hcongr, integral_finsetSum]
        · have hSpos_eq : Finset.univ.filter (fun i : Fin (n + 2) ↦ 0 < c i) =
              Spos'.map Fin.castSuccEmb := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply, Spos']
            cases x using Fin.lastCases with
            | last =>
              have hnl : ¬ 0 < c (Fin.last (n + 1)) := hcl_neg.not_gt
              simp [hnl, (Fin.castSucc_lt_last _).ne]
            | cast k =>
              simp [c', Fin.castSucc_inj]
          rw [hSpos_eq, Finset.sum_map]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          have hr : cl / c' i < 1 := (div_lt_one hci).mpr (hcl_neg.trans hci)
          rw [integral_const_mul, (integral_Ioi_exp_neg_one_sub_mul hr).2,
            mul_zero, neg_zero, Real.exp_zero, one_div, h1_div_one_sub hci.ne' (hcl_ne i)]
          simp only [Fin.castSuccEmb_apply]
          calc w' i * Real.exp (-t / c' i) * (c' i / (c' i - cl))
              = (w' i * (c' i / (c' i - cl))) * Real.exp (-t / c' i) := by ring
            _ = w i.castSucc * Real.exp (-t / c i.castSucc) := by rw [hw_rel i]
        · intro i hi
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          have hr : cl / c' i < 1 := (div_lt_one hci).mpr (hcl_neg.trans hci)
          exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
      · -- Subcase 1b: cl < 0 and t < 0
        intro t ht
        rw [measureReal_pi_expMeasure_step]
        let b : ℝ := t / cl
        have hb_pos : 0 < b := div_pos_of_neg_of_neg ht hcl_neg
        let f : ℝ → ℝ := fun u ↦ Real.exp (-u) *
          (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
            {w'' | t - cl * u ≤ ∑ i, c' i * w'' i}
        have hf_eq_Ioo : EqOn f
            (fun u ↦ Real.exp (-u) - ∑ i ∈ Sneg',
              (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)))
            (Ioo 0 b) := by
          intro u ⟨_, hub⟩
          have htu_neg : t - cl * u < 0 := by
            have : cl * b < cl * u := mul_lt_mul_of_neg_left hub hcl_neg
            have hclb : cl * b = t := mul_div_cancel₀ t hcl_neg.ne
            linarith
          dsimp only [f]
          rw [ih_neg (t - cl * u) htu_neg, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (Real.exp (-u)) (w' i), mul_assoc,
            hexp_split (c' i) t u hci.ne, mul_assoc]
        have hf_int_Ioc : IntegrableOn f (Ioc 0 b) := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          refine IntegrableOn.congr_fun ?_ (fun u hu ↦ (hf_eq_Ioo hu).symm) measurableSet_Ioo
          refine Integrable.sub ?_ ?_
          · exact ((Continuous.rexp (by fun_prop)).continuousOn).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          · refine integrable_finsetSum _ fun i _ ↦ ?_
            exact (((Continuous.rexp (by fun_prop)).const_mul _).continuousOn).integrableOn_Icc
              |>.mono_set Ioo_subset_Icc_self
        have hf_eq_Ioi : EqOn f
            (fun u ↦ ∑ i ∈ Spos',
              (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)))
            (Ioi b) := by
          intro u (hub : b < u)
          have htu_nonneg : 0 ≤ t - cl * u := by
            have : cl * u < cl * b := mul_lt_mul_of_neg_left hub hcl_neg
            have hclb : cl * b = t := mul_div_cancel₀ t hcl_neg.ne
            linarith
          dsimp only [f]
          rw [ih_nonneg (t - cl * u) htu_nonneg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (Real.exp (-u)) (w' i), mul_assoc,
            hexp_split (c' i) t u hci.ne', mul_assoc]
        have hf_int_Ioi : IntegrableOn f (Ioi b) := by
          refine IntegrableOn.congr_fun ?_ (fun u hu ↦ (hf_eq_Ioi hu).symm) measurableSet_Ioi
          refine integrable_finsetSum _ fun i hi ↦ ?_
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          have hr : cl / c' i < 1 := (div_lt_one hci).mpr (hcl_neg.trans hci)
          exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
        change ∫ u in Ioi 0, f u = _
        rw [← Ioc_union_Ioi_eq_Ioi hb_pos.le,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int_Ioc hf_int_Ioi]
        have hint1 : ∫ u in Ioc 0 b, f u =
            (1 - Real.exp (-b)) - ∑ i ∈ Sneg', w i.castSucc * Real.exp (-t / c' i) +
              Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc := by
          rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hf_eq_Ioo,
            ← integral_Ioc_eq_integral_Ioo, integral_sub]
          · rw [integral_Ioc_exp_neg hb_pos.le, integral_finsetSum]
            · have hsum_neg : ∑ i ∈ Sneg',
                  ∫ u in Ioc 0 b,
                    (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)) =
                  ∑ i ∈ Sneg', (w i.castSucc * Real.exp (-t / c' i) -
                    Real.exp (-b) * w i.castSucc) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
                have hr_ne : cl / c' i ≠ 1 :=
                  fun h ↦ hcl_ne i ((div_eq_one_iff_eq hci.ne).mp h).symm
                rw [integral_const_mul, integral_Ioc_exp_neg_one_sub_mul hb_pos.le hr_ne]
                have hexp_b : Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b)) =
                    Real.exp (-b) := by
                  rw [← Real.exp_add]
                  congr 1
                  dsimp only [b]
                  field_simp [hci.ne, hcl_neg.ne]
                  ring
                have hinv := h1_div_one_sub hci.ne (hcl_ne i)
                calc (w' i * Real.exp (-t / c' i)) *
                        ((1 - Real.exp (-((1 - cl / c' i) * b))) / (1 - cl / c' i))
                    = (w' i * (1 - cl / c' i)⁻¹) *
                        (Real.exp (-t / c' i) -
                          Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b))) := by ring
                  _ = (w' i * (c' i / (c' i - cl))) * (Real.exp (-t / c' i) - Real.exp (-b)) := by
                        rw [hinv, hexp_b]
                  _ = w i.castSucc * Real.exp (-t / c' i) - Real.exp (-b) * w i.castSucc := by
                        rw [hw_rel i]; ring
              rw [hsum_neg, Finset.sum_sub_distrib, ← Finset.mul_sum]
              ring
            · intro i _
              exact (((Continuous.rexp (by fun_prop)).const_mul _).continuousOn).integrableOn_Icc
                |>.mono_set Ioc_subset_Icc_self
          · exact ((Continuous.rexp (by fun_prop)).continuousOn).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          · refine integrable_finsetSum _ fun i _ ↦ ?_
            exact (((Continuous.rexp (by fun_prop)).const_mul _).continuousOn).integrableOn_Icc
              |>.mono_set Ioc_subset_Icc_self
        have hint2 : ∫ u in Ioi b, f u = Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc := by
          rw [setIntegral_congr_fun measurableSet_Ioi hf_eq_Ioi, integral_finsetSum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
            have hr : cl / c' i < 1 := (div_lt_one hci).mpr (hcl_neg.trans hci)
            rw [integral_const_mul, (integral_Ioi_exp_neg_one_sub_mul hr).2]
            have hexp_b : Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b)) =
                Real.exp (-b) := by
              rw [← Real.exp_add]
              congr 1
              dsimp only [b]
              field_simp [hci.ne', hcl_neg.ne]
              ring
            have hinv := h1_div_one_sub hci.ne' (hcl_ne i)
            calc (w' i * Real.exp (-t / c' i)) *
                    (Real.exp (-((1 - cl / c' i) * b)) / (1 - cl / c' i))
                = (w' i * (1 - cl / c' i)⁻¹) *
                    (Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b))) := by ring
              _ = Real.exp (-b) * w i.castSucc := by rw [hinv, hexp_b, hw_rel i, mul_comm]
          · intro i hi
            have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
            have hr : cl / c' i < 1 := (div_lt_one hci).mpr (hcl_neg.trans hci)
            exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
        rw [hint1, hint2]
        have hSneg_eq : Finset.univ.filter (fun i : Fin (n + 2) ↦ c i < 0) =
            insert (Fin.last (n + 1)) (Sneg'.map Fin.castSuccEmb) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply, Sneg']
          cases x using Fin.lastCases with
          | last =>
            have hll : c (Fin.last (n + 1)) < 0 := hcl_neg
            simp [hll]
          | cast k => simp [c', Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne]
        rw [hSneg_eq, Finset.sum_insert]
        · rw [Finset.sum_map]
          simp only [Fin.castSuccEmb_apply]
          have hb_eq : -b = -t / cl := by dsimp [b]; ring
          have hcomb : Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc +
              Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc =
              Real.exp (-b) * (1 - w (Fin.last (n + 1))) := by
            rw [← mul_add, add_comm, hsum_w]
          change (1 - Real.exp (-b) - ∑ i ∈ Sneg', w i.castSucc * Real.exp (-t / c' i) +
            Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc) +
            Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc =
            1 - (w (Fin.last (n + 1)) * Real.exp (-t / cl) +
              ∑ x ∈ Sneg', w x.castSucc * Real.exp (-t / c' x))
          rw [← hb_eq]
          linarith [hcomb]
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _ hk
          exact (Fin.castSucc_lt_last k).ne hk
    · -- Case 2: 0 < cl
      constructor
      · -- Subcase 2a: 0 < cl and 0 ≤ t
        intro t ht
        rw [measureReal_pi_expMeasure_step]
        let b : ℝ := t / cl
        have hb_nonneg : 0 ≤ b := div_nonneg ht hcl_pos.le
        let f : ℝ → ℝ := fun u ↦ Real.exp (-u) *
          (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
            {w'' | t - cl * u ≤ ∑ i, c' i * w'' i}
        have hf_eq_Ioo : EqOn f
            (fun u ↦ ∑ i ∈ Spos',
              (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)))
            (Ioo 0 b) := by
          intro u ⟨_, hub⟩
          have htu_nonneg : 0 ≤ t - cl * u := by
            have : cl * u < cl * b := mul_lt_mul_of_pos_left hub hcl_pos
            have hclb : cl * b = t := mul_div_cancel₀ t hcl_pos.ne'
            linarith
          dsimp only [f]
          rw [ih_nonneg (t - cl * u) htu_nonneg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (Real.exp (-u)) (w' i), mul_assoc,
            hexp_split (c' i) t u hci.ne', mul_assoc]
        have hf_int_Ioc : IntegrableOn f (Ioc 0 b) := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          refine IntegrableOn.congr_fun ?_ (fun u hu ↦ (hf_eq_Ioo hu).symm) measurableSet_Ioo
          refine integrable_finsetSum _ fun i _ ↦ ?_
          exact (((Continuous.rexp (by fun_prop)).const_mul _).continuousOn).integrableOn_Icc
            |>.mono_set Ioo_subset_Icc_self
        have hf_eq_Ioi : EqOn f
            (fun u ↦ Real.exp (-u) - ∑ i ∈ Sneg',
              (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)))
            (Ioi b) := by
          intro u (hub : b < u)
          have htu_neg : t - cl * u < 0 := by
            have : cl * b < cl * u := mul_lt_mul_of_pos_left hub hcl_pos
            have hclb : cl * b = t := mul_div_cancel₀ t hcl_pos.ne'
            linarith
          dsimp only [f]
          rw [ih_neg (t - cl * u) htu_neg, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (Real.exp (-u)) (w' i), mul_assoc,
            hexp_split (c' i) t u hci.ne, mul_assoc]
        have hf_int_Ioi : IntegrableOn f (Ioi b) := by
          refine IntegrableOn.congr_fun ?_ (fun u hu ↦ (hf_eq_Ioi hu).symm) measurableSet_Ioi
          refine Integrable.sub integral_Ioi_exp_neg.1 ?_
          refine integrable_finsetSum _ fun i hi ↦ ?_
          have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
          have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
          exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
        change ∫ u in Ioi 0, f u = _
        rw [← Ioc_union_Ioi_eq_Ioi hb_nonneg,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int_Ioc hf_int_Ioi]
        have hint1 : ∫ u in Ioc 0 b, f u =
            ∑ i ∈ Spos', w i.castSucc * Real.exp (-t / c' i) -
              Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc := by
          rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hf_eq_Ioo,
            ← integral_Ioc_eq_integral_Ioo, integral_finsetSum]
          · have hsum_pos : ∑ i ∈ Spos',
                ∫ u in Ioc 0 b,
                  (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u)) =
                ∑ i ∈ Spos', (w i.castSucc * Real.exp (-t / c' i) -
                  Real.exp (-b) * w i.castSucc) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hci : 0 < c' i := (Finset.mem_filter.mp hi).2
              have hr_ne : cl / c' i ≠ 1 := fun h ↦ hcl_ne i ((div_eq_one_iff_eq hci.ne').mp h).symm
              rw [integral_const_mul, integral_Ioc_exp_neg_one_sub_mul hb_nonneg hr_ne]
              have hexp_b : Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b)) =
                  Real.exp (-b) := by
                rw [← Real.exp_add]
                congr 1
                dsimp only [b]
                field_simp [hci.ne', hcl_pos.ne']
                ring
              have hinv := h1_div_one_sub hci.ne' (hcl_ne i)
              calc (w' i * Real.exp (-t / c' i)) *
                      ((1 - Real.exp (-((1 - cl / c' i) * b))) / (1 - cl / c' i))
                  = (w' i * (1 - cl / c' i)⁻¹) *
                      (Real.exp (-t / c' i) -
                        Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b))) := by ring
                _ = (w' i * (c' i / (c' i - cl))) * (Real.exp (-t / c' i) - Real.exp (-b)) := by
                      rw [hinv, hexp_b]
                _ = w i.castSucc * Real.exp (-t / c' i) - Real.exp (-b) * w i.castSucc := by
                      rw [hw_rel i]; ring
            rw [hsum_pos, Finset.sum_sub_distrib, ← Finset.mul_sum]
          · intro i _
            exact (((Continuous.rexp (by fun_prop)).const_mul _).continuousOn).integrableOn_Icc
              |>.mono_set Ioc_subset_Icc_self
        have hint2 : ∫ u in Ioi b, f u =
            Real.exp (-b) - Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc := by
          rw [setIntegral_congr_fun measurableSet_Ioi hf_eq_Ioi,
            integral_sub integral_Ioi_exp_neg.1]
          · rw [integral_Ioi_exp_neg.2, integral_finsetSum, Finset.mul_sum]
            · congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
              have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
              rw [integral_const_mul, (integral_Ioi_exp_neg_one_sub_mul hr).2]
              have hexp_b : Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b)) =
                  Real.exp (-b) := by
                rw [← Real.exp_add]
                congr 1
                dsimp only [b]
                field_simp [hci.ne, hcl_pos.ne']
                ring
              have hinv := h1_div_one_sub hci.ne (hcl_ne i)
              calc (w' i * Real.exp (-t / c' i)) *
                      (Real.exp (-((1 - cl / c' i) * b)) / (1 - cl / c' i))
                  = (w' i * (1 - cl / c' i)⁻¹) *
                      (Real.exp (-t / c' i) * Real.exp (-((1 - cl / c' i) * b))) := by ring
                _ = Real.exp (-b) * w i.castSucc := by rw [hinv, hexp_b, hw_rel i, mul_comm]
            · intro i hi
              have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
              have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
              exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
          · refine integrable_finsetSum _ fun i hi ↦ ?_
            have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
            have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
            exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
        rw [hint1, hint2]
        have hSpos_eq : Finset.univ.filter (fun i : Fin (n + 2) ↦ 0 < c i) =
            insert (Fin.last (n + 1)) (Spos'.map Fin.castSuccEmb) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply, Spos']
          cases x using Fin.lastCases with
          | last =>
            have hll : 0 < c (Fin.last (n + 1)) := hcl_pos
            simp [hll]
          | cast k => simp [c', Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne]
        rw [hSpos_eq, Finset.sum_insert]
        · rw [Finset.sum_map]
          simp only [Fin.castSuccEmb_apply]
          have hb_eq : -b = -t / cl := by dsimp [b]; ring
          have hcomb : Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc +
              Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc =
              Real.exp (-b) * (1 - w (Fin.last (n + 1))) := by
            rw [← mul_add, hsum_w]
          change (∑ i ∈ Spos', w i.castSucc * Real.exp (-t / c' i) -
            Real.exp (-b) * ∑ i ∈ Spos', w i.castSucc) +
            (Real.exp (-b) - Real.exp (-b) * ∑ i ∈ Sneg', w i.castSucc) =
            w (Fin.last (n + 1)) * Real.exp (-t / cl) +
              ∑ x ∈ Spos', w x.castSucc * Real.exp (-t / c' x)
          rw [← hb_eq]
          linarith [hcomb]
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _ hk
          exact (Fin.castSucc_lt_last k).ne hk
      · -- Subcase 2b: 0 < cl and t < 0
        intro t ht
        rw [measureReal_pi_expMeasure_step]
        have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
            (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)).real
              {w'' | t - cl * u ≤ ∑ i, c' i * w'' i} =
          ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - ∑ i ∈ Sneg',
            (w' i * Real.exp (-t / c' i)) * Real.exp (-((1 - cl / c' i) * u))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have htu : t - cl * u < 0 := by
            have : 0 < cl * u := mul_pos hcl_pos hu
            linarith
          rw [ih_neg (t - cl * u) htu, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (Real.exp (-u)) (w' i), mul_assoc,
            hexp_split (c' i) t u hci.ne, mul_assoc]
        rw [hcongr, integral_sub integral_Ioi_exp_neg.1]
        · rw [integral_Ioi_exp_neg.2, neg_zero, Real.exp_zero, integral_finsetSum]
          · have hSneg_eq : Finset.univ.filter (fun i : Fin (n + 2) ↦ c i < 0) =
                Sneg'.map Fin.castSuccEmb := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castSuccEmb_apply, Sneg']
              cases x using Fin.lastCases with
              | last =>
                have hnl : ¬ c (Fin.last (n + 1)) < 0 := hcl_pos.not_gt
                simp [hnl, (Fin.castSucc_lt_last _).ne]
              | cast k => simp [c', Fin.castSucc_inj]
            rw [hSneg_eq, Finset.sum_map]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
            have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
            rw [integral_const_mul, (integral_Ioi_exp_neg_one_sub_mul hr).2,
              mul_zero, neg_zero, Real.exp_zero, one_div, h1_div_one_sub hci.ne (hcl_ne i)]
            simp only [Fin.castSuccEmb_apply]
            calc w' i * Real.exp (-t / c' i) * (c' i / (c' i - cl))
                = (w' i * (c' i / (c' i - cl))) * Real.exp (-t / c' i) := by ring
              _ = w i.castSucc * Real.exp (-t / c i.castSucc) := by rw [hw_rel i]
          · intro i hi
            have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
            have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
            exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _
        · refine integrable_finsetSum _ fun i hi ↦ ?_
          have hci : c' i < 0 := (Finset.mem_filter.mp hi).2
          have hr : cl / c' i < 1 := (div_lt_one_of_neg hci).mpr (hci.trans hcl_pos)
          exact (integral_Ioi_exp_neg_one_sub_mul hr).1.const_mul _

/-- Closed-form tail probability of a linear combination of `M` independent unit-rate exponential
random variables at a nonnegative threshold `0 ≤ t`, assuming pairwise distinct nonzero weights. -/
theorem expLinearTail_of_nonneg {M : ℕ} (hM : 1 ≤ M) {c : Fin M → ℝ}
    (hc : Function.Injective c) (hc0 : ∀ i, c i ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin M ↦ expMeasure 1)).real {w : Fin M → ℝ | t ≤ ∑ i, c i * w i} =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < c i),
        (c i ^ (M - 1) / ∏ j ∈ Finset.univ.erase i, (c i - c j)) * Real.exp (-t / c i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simpa using (expLinearTail_aux n c hc hc0).1 t ht

/-- Closed-form tail probability of a linear combination of `M` independent unit-rate exponential
random variables at a negative threshold `t < 0`, assuming pairwise distinct nonzero weights. -/
theorem expLinearTail_of_neg {M : ℕ} (hM : 1 ≤ M) {c : Fin M → ℝ}
    (hc : Function.Injective c) (hc0 : ∀ i, c i ≠ 0) {t : ℝ} (ht : t < 0) :
    (Measure.pi (fun _ : Fin M ↦ expMeasure 1)).real {w : Fin M → ℝ | t ≤ ∑ i, c i * w i} =
      1 - ∑ i ∈ Finset.univ.filter (fun i ↦ c i < 0),
        (c i ^ (M - 1) / ∏ j ∈ Finset.univ.erase i, (c i - c j)) * Real.exp (-t / c i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simpa using (expLinearTail_aux n c hc hc0).2 t ht

/-- Closed-form probability that a linear combination of `M` independent unit-rate exponential
random variables is nonnegative, assuming pairwise distinct nonzero weights. -/
theorem expLinearTail_zero {M : ℕ} (hM : 1 ≤ M) {c : Fin M → ℝ}
    (hc : Function.Injective c) (hc0 : ∀ i, c i ≠ 0) :
    (Measure.pi (fun _ : Fin M ↦ expMeasure 1)).real {w : Fin M → ℝ | 0 ≤ ∑ i, c i * w i} =
      ∑ i : Fin M, (c i ^ (M - 1) * (if 0 < c i then 1 else 0)) /
        ∏ j ∈ Finset.univ.erase i, (c i - c j) := by
  rw [expLinearTail_of_nonneg hM hc hc0 le_rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · simp [div_eq_mul_inv]
  · simp

/-! ### Frullani & Second-Order Exponential Combination Integrals on `Set.Ioi 0` -/

private lemma integrableOn_exp_neg_div_Ioi_of_pos {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / a) / t) (Ioi ε) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a⁻¹ * t))) (Ioi ε) := by
    have h := integral_Ioi_exp_neg_one_sub_mul (r := 1 - a⁻¹) (a := ε) (by linarith [inv_pos.2 ha])
    simpa [sub_sub_cancel] using h.1
  refine (hint.const_mul ε⁻¹).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
    have ht_pos : 0 < t := hε.trans ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) ht_pos.le)]
    have hinv : t⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ ht_pos hε).mpr ht.le
    calc Real.exp (-t / a) / t = Real.exp (-(a⁻¹ * t)) * t⁻¹ := by
          rw [div_eq_mul_inv, neg_div, div_eq_mul_inv, mul_comm t a⁻¹]
      _ ≤ Real.exp (-(a⁻¹ * t)) * ε⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
      _ = ε⁻¹ * Real.exp (-(a⁻¹ * t)) := mul_comm _ _

private lemma integrableOn_exp_neg_div_sq_Ioi_of_pos {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / a) / t ^ 2) (Ioi ε) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a⁻¹ * t))) (Ioi ε) := by
    have h := integral_Ioi_exp_neg_one_sub_mul (r := 1 - a⁻¹) (a := ε) (by linarith [inv_pos.2 ha])
    simpa [sub_sub_cancel] using h.1
  refine (hint.const_mul (ε ^ 2)⁻¹).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
    have ht_pos : 0 < t := hε.trans ht
    have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg t))]
    have hinv : (t ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos ht_pos) hsq_pos).mpr (by gcongr)
    calc Real.exp (-t / a) / t ^ 2 = Real.exp (-(a⁻¹ * t)) * (t ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, neg_div, div_eq_mul_inv, mul_comm t a⁻¹]
      _ ≤ Real.exp (-(a⁻¹ * t)) * (ε ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
      _ = (ε ^ 2)⁻¹ * Real.exp (-(a⁻¹ * t)) := mul_comm _ _

private lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1| ≤ x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have hlow : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  -- Differentiate g(t) = 1 - t + t^2 / 2 - exp(-t): g(0) = 0, g'(t) = t - 1 + exp(-t) ≥ 0 for t ≥ 0
  have hupper : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hg_mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      have hdg : HasDerivAt g (t - 1 + Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have hs : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
            · rfl
            · norm_num
          have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1
            norm_num
          exact hs.add hsq
        have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_exp_neg_linear 1 t)
        convert h1.sub h2 using 1
        ring
      rw [hdg.deriv]
      linarith [Real.add_one_le_exp (-t)]
    have h0x := hg_mono self_mem_Ici hx hx
    dsimp only [g] at h0x
    norm_num at h0x
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma frullani_integrable_and_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-p * t) - Real.exp (-q * t)) / t = Real.log (q / p) := by
  wlog hpq : p ≤ q generalizing p q
  · have hqp : q ≤ p := (not_le.mp hpq).le
    obtain ⟨hint, heval⟩ := this hq hp hqp
    refine ⟨?_, ?_⟩
    · refine hint.neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.neg_apply]
      ring
    · calc ∫ t in Ioi (0 : ℝ), (Real.exp (-p * t) - Real.exp (-q * t)) / t
          = ∫ t in Ioi (0 : ℝ), -((Real.exp (-q * t) - Real.exp (-p * t)) / t) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring
        _ = -∫ t in Ioi (0 : ℝ), (Real.exp (-q * t) - Real.exp (-p * t)) / t := integral_neg _
        _ = -Real.log (p / q) := by rw [heval]
        _ = Real.log (q / p) := by rw [← Real.log_inv, inv_div]
  have hint_Ioc :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Ioc 0 1) := by
    refine (integrableOn_const (C := p + q) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
      have h1 : |Real.exp (-p * t) - 1| ≤ p * t := by
        simpa [neg_mul] using abs_exp_neg_sub_one_le (mul_nonneg hp.le ht0.le)
      have h2 : |Real.exp (-q * t) - 1| ≤ q * t := by
        simpa [neg_mul] using abs_exp_neg_sub_one_le (mul_nonneg hq.le ht0.le)
      have hnum : |Real.exp (-p * t) - Real.exp (-q * t)| ≤ (p + q) * t := by
        calc |Real.exp (-p * t) - Real.exp (-q * t)|
            = |(Real.exp (-p * t) - 1) - (Real.exp (-q * t) - 1)| := by ring_nf
          _ ≤ |Real.exp (-p * t) - 1| + |Real.exp (-q * t) - 1| := abs_sub _ _
          _ ≤ p * t + q * t := add_le_add h1 h2
          _ = (p + q) * t := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
      exact (div_le_iff₀ ht0).mpr hnum
  have hint_Ioi1 :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Ioi 1) := by
    have hp' : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / p⁻¹) / t) (Ioi 1) :=
      integrableOn_exp_neg_div_Ioi_of_pos (inv_pos.2 hp) zero_lt_one
    have hq' : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / q⁻¹) / t) (Ioi 1) :=
      integrableOn_exp_neg_div_Ioi_of_pos (inv_pos.2 hq) zero_lt_one
    refine (hp'.sub hq').congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, div_inv_eq_mul, neg_mul, sub_div]
    ring_nf
  have hint_Ioi0 :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-p * t) - Real.exp (-q * t)) / t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_Ioc.union hint_Ioi1
  refine ⟨hint_Ioi0, ?_⟩
  let F : ℝ × ℝ → ℝ := fun z ↦ Real.exp (-z.2 * z.1)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioc p q))) :=
    (Continuous.rexp (by fun_prop)).aestronglyMeasurable
  have hF_prod : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioc p q) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hpu, _⟩
      have hu : 0 < u := hp.trans hpu
      have h := (integral_Ioi_exp_neg_one_sub_mul (r := 1 - u) (a := 0) (by linarith)).1
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp [F, sub_sub_cancel, neg_mul]
    · have hdom : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc p q) :=
        ((continuousOn_id.inv₀ fun u (hu : u ∈ Icc p q) ↦ (hp.trans_le hu.1).ne')
          |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine hdom.congr_fun (fun u ⟨hpu, _⟩ ↦ ?_) measurableSet_Ioc
      have hu : 0 < u := hp.trans hpu
      have h := (integral_Ioi_exp_neg_one_sub_mul (r := 1 - u) (a := 0) (by linarith)).2
      simp only [sub_sub_cancel, mul_zero, neg_zero, Real.exp_zero, one_div] at h
      symm
      calc ∫ t in Ioi (0 : ℝ), ‖F (t, u)‖
          = ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
              simp [F, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]
        _ = u⁻¹ := h
  have hF_swap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioi (0 : ℝ)) (Ioc p q) F
  have hF_prod_eq := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    F hF_prod
  have hF_prod_eq' := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z : ℝ × ℝ ↦ F z.swap) hF_prod.swap
  have hlhs : ∫ t in Ioi (0 : ℝ), ∫ u in Ioc p q, F (t, u) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-p * t) - Real.exp (-q * t)) / t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← intervalIntegral.integral_of_le hpq]
    have hderiv : ∀ u ∈ uIcc p q,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x * t) / t) (Real.exp (-u * t)) u := fun u _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -x * t) (-1 * t) u :=
        ((hasDerivAt_id u).neg).mul_const t
      convert (hd.exp.neg).div_const t using 1
      field_simp [ht.ne']
    have hintu : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u * t)) volume p q :=
      (Continuous.rexp (by fun_prop)).intervalIntegrable p q
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintu]
    ring
  have hrhs : ∫ u in Ioc p q, ∫ t in Ioi (0 : ℝ), F (t, u) = Real.log (q / p) := by
    have hcongr : ∫ u in Ioc p q, ∫ t in Ioi (0 : ℝ), F (t, u) = ∫ u in Ioc p q, u⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u ⟨hpu, _⟩ ↦ ?_
      have hu : 0 < u := hp.trans hpu
      have h := (integral_Ioi_exp_neg_one_sub_mul (r := 1 - u) (a := 0) (by linarith)).2
      simp only [sub_sub_cancel, mul_zero, neg_zero, Real.exp_zero, one_div] at h
      simpa [F, neg_mul] using h
    rw [hcongr, ← intervalIntegral.integral_of_le hpq, integral_inv_of_pos hp hq]
  calc ∫ t in Ioi (0 : ℝ), (Real.exp (-p * t) - Real.exp (-q * t)) / t
      = ∫ t in Ioi (0 : ℝ), ∫ u in Ioc p q, F (t, u) := hlhs.symm
    _ = ∫ z in Ioi (0 : ℝ) ×ˢ Ioc p q, F z := hF_prod_eq.symm
    _ = ∫ z in Ioc p q ×ˢ Ioi (0 : ℝ), F z.swap := hF_swap.symm
    _ = ∫ u in Ioc p q, ∫ t in Ioi (0 : ℝ), F (t, u) := hF_prod_eq'
    _ = Real.log (q / p) := hrhs

private lemma sum_exp_div_eq_diff {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    (hd : ∑ i ∈ s, d i = 0) (i₀ : ι) (t : ℝ) :
    (∑ i ∈ s, d i * Real.exp (-t / a i)) / t =
      ∑ i ∈ s, d i * ((Real.exp (-(a i)⁻¹ * t) - Real.exp (-(a i₀)⁻¹ * t)) / t) := by
  have hz : ∑ i ∈ s, d i * Real.exp (-(a i₀)⁻¹ * t) = 0 := by
    rw [← Finset.sum_mul, hd, zero_mul]
  calc (∑ i ∈ s, d i * Real.exp (-t / a i)) / t
      = (∑ i ∈ s, d i * Real.exp (-(a i)⁻¹ * t) -
          ∑ i ∈ s, d i * Real.exp (-(a i₀)⁻¹ * t)) / t := by
          rw [hz, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [neg_div, div_eq_mul_inv, mul_comm t (a i)⁻¹, neg_mul]
    _ = (∑ i ∈ s, d i * (Real.exp (-(a i)⁻¹ * t) - Real.exp (-(a i₀)⁻¹ * t))) / t := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ s, d i * ((Real.exp (-(a i)⁻¹ * t) - Real.exp (-(a i₀)⁻¹ * t)) / t) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `(∑ i ∈ s, d i * exp (-t / a i)) / t` on `(0, ∞)` when `0 < a i` on `s`
and `∑ i ∈ s, d i = 0`. -/
theorem integrableOn_sum_exp_div_self {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∑ i ∈ s, d i = 0) :
    IntegrableOn (fun t : ℝ ↦ (∑ i ∈ s, d i * Real.exp (-t / a i)) / t) (Ioi 0) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  refine IntegrableOn.congr_fun ?_
    (fun t _ ↦ (sum_exp_div_eq_diff s d a hd i₀ t).symm) measurableSet_Ioi
  refine integrable_finsetSum s fun i hi ↦ ?_
  exact (frullani_integrable_and_integral (inv_pos.2 (ha i hi)) (inv_pos.2 (ha i₀ hi₀))).1.const_mul
    (d i)

/-- Classical Frullani sum integral: for `0 < a i` on `s` and `∑ i ∈ s, d i = 0`,
`∫ t in Ioi 0, (∑ i ∈ s, d i * exp (-t / a i)) / t = ∑ i ∈ s, d i * log (a i)`. -/
theorem integral_Ioi_sum_exp_div_self {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∑ i ∈ s, d i = 0) :
    ∫ t in Ioi (0 : ℝ), (∑ i ∈ s, d i * Real.exp (-t / a i)) / t =
      ∑ i ∈ s, d i * Real.log (a i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have ha0 : 0 < a i₀ := ha i₀ hi₀
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ sum_exp_div_eq_diff s d a hd i₀ t,
    integral_finsetSum]
  · have heval : ∀ i ∈ s,
        ∫ t in Ioi (0 : ℝ),
            d i * ((Real.exp (-(a i)⁻¹ * t) - Real.exp (-(a i₀)⁻¹ * t)) / t) =
          d i * (Real.log (a i) - Real.log (a i₀)) := by
      intro i hi
      have hai := ha i hi
      rw [integral_const_mul,
        (frullani_integrable_and_integral (inv_pos.2 hai) (inv_pos.2 ha0)).2,
        div_inv_eq_mul, inv_mul_eq_div, Real.log_div hai.ne' ha0.ne']
    rw [Finset.sum_congr rfl heval]
    have hconst : ∑ i ∈ s, d i * (Real.log (a i) - Real.log (a i₀)) =
        ∑ i ∈ s, (d i * Real.log (a i) - d i * Real.log (a i₀)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hconst, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
  · intro i hi
    exact (frullani_integrable_and_integral (inv_pos.2 (ha i hi)) (inv_pos.2 ha0)).1.const_mul
      (d i)

private lemma abs_sum_exp_le_sq_bound {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hc0 : ∑ i ∈ s, c i = 0) (hc1 : ∑ i ∈ s, c i / a i = 0)
    {t : ℝ} (ht0 : 0 ≤ t) :
    |∑ i ∈ s, c i * Real.exp (-t / a i)| ≤ (∑ i ∈ s, |c i| / (2 * (a i) ^ 2)) * t ^ 2 := by
  have hz0 : ∑ i ∈ s, c i * 1 = 0 := by simp [hc0]
  have hz1 : ∑ i ∈ s, c i * (t / a i) = 0 := by
    calc ∑ i ∈ s, c i * (t / a i) = t * ∑ i ∈ s, c i / a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hc1, mul_zero]
  have hnum_eq : ∑ i ∈ s, c i * Real.exp (-t / a i) =
      ∑ i ∈ s, c i * (Real.exp (-(t / a i)) - (1 - t / a i)) := by
    calc ∑ i ∈ s, c i * Real.exp (-t / a i)
        = ∑ i ∈ s, c i * Real.exp (-(t / a i)) -
            ∑ i ∈ s, c i * 1 + ∑ i ∈ s, c i * (t / a i) := by
            rw [hz0, hz1, sub_zero, add_zero]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_div]
      _ = ∑ i ∈ s, c i * (Real.exp (-(t / a i)) - (1 - t / a i)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum_eq]
  calc |∑ i ∈ s, c i * (Real.exp (-(t / a i)) - (1 - t / a i))|
      ≤ ∑ i ∈ s, |c i * (Real.exp (-(t / a i)) - (1 - t / a i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |c i| * |Real.exp (-(t / a i)) - (1 - t / a i)| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i ∈ s, |c i| * ((t / a i) ^ 2 / 2) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_add_le (div_nonneg ht0 (ha i hi).le))
            (abs_nonneg _)
    _ = (∑ i ∈ s, |c i| / (2 * (a i) ^ 2)) * t ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `(∑ i ∈ s, c i * exp (-t / a i)) / t ^ 2` on `(0, ∞)` when `0 < a i` on `s`,
`∑ i ∈ s, c i = 0`, and `∑ i ∈ s, c i / a i = 0`. -/
theorem integrableOn_sum_exp_div_sq {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hc0 : ∑ i ∈ s, c i = 0) (hc1 : ∑ i ∈ s, c i / a i = 0) :
    IntegrableOn (fun t : ℝ ↦ (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2) (Ioi 0) := by
  let C : ℝ := ∑ i ∈ s, |c i| / (2 * (a i) ^ 2)
  have hint_Ioc :
      IntegrableOn (fun t : ℝ ↦ (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2) (Ioc 0 1) := by
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
    exact (div_le_iff₀ (sq_pos_of_pos ht0)).mpr (abs_sum_exp_le_sq_bound s c a ha hc0 hc1 ht0.le)
  have hint_Ioi1 :
      IntegrableOn (fun t : ℝ ↦ (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2) (Ioi 1) := by
    have hsum_eq : ∀ t : ℝ,
        (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2 =
          ∑ i ∈ s, c i * (Real.exp (-t / a i) / t ^ 2) := fun t ↦ by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine IntegrableOn.congr_fun ?_ (fun t _ ↦ (hsum_eq t).symm) measurableSet_Ioi
    exact integrable_finsetSum s fun i hi ↦
      (integrableOn_exp_neg_div_sq_Ioi_of_pos (ha i hi) zero_lt_one).const_mul (c i)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint_Ioc.union hint_Ioi1

/-- Second-order Frullani integral: for `0 < a i` on `s`, `∑ i ∈ s, c i = 0`, and
`∑ i ∈ s, c i / a i = 0`,
`∫ t in Ioi 0, (∑ i ∈ s, c i * exp (-t / a i)) / t ^ 2 = -∑ i ∈ s, (c i / a i) * log (a i)`. -/
theorem integral_Ioi_sum_exp_div_sq {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hc0 : ∑ i ∈ s, c i = 0) (hc1 : ∑ i ∈ s, c i / a i = 0) :
    ∫ t in Ioi (0 : ℝ), (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2 =
      -∑ i ∈ s, (c i / a i) * Real.log (a i) := by
  let u : ℝ → ℝ := fun t ↦ ∑ i ∈ s, c i * Real.exp (-t / a i)
  let u' : ℝ → ℝ := fun t ↦ ∑ i ∈ s, -(c i / a i) * Real.exp (-t / a i)
  let v : ℝ → ℝ := fun t ↦ -t⁻¹
  let v' : ℝ → ℝ := fun t ↦ (t ^ 2)⁻¹
  have huv_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦ by
    have hterm : ∀ i ∈ s,
        HasDerivAt (fun x : ℝ ↦ c i * Real.exp (-x / a i))
          (-(c i / a i) * Real.exp (-t / a i)) t := fun i _ ↦ by
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-((a i)⁻¹ * x)))
          (-(a i)⁻¹ * Real.exp (-((a i)⁻¹ * t))) t := hasDerivAt_exp_neg_linear (a i)⁻¹ t
      have he' : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / a i))
          (-(a i)⁻¹ * Real.exp (-t / a i)) t := by
        have hf : (fun x : ℝ ↦ Real.exp (-x / a i)) = fun x : ℝ ↦ Real.exp (-((a i)⁻¹ * x)) := by
          ext x; rw [neg_div, div_eq_mul_inv, mul_comm x (a i)⁻¹]
        rw [hf]
        convert he using 1
        rw [neg_div, div_eq_mul_inv, mul_comm t (a i)⁻¹]
      convert he'.const_mul (c i) using 1
      ring
    simpa [u, u'] using HasDerivAt.fun_sum hterm
  have hv_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t (ht : 0 < t) ↦ by
    convert ((hasDerivAt_inv ht.ne').neg) using 1
    simp [v']
  have huv' : IntegrableOn (u * v') (Ioi 0) :=
    (integrableOn_sum_exp_div_sq s c a ha hc0 hc1).congr_fun
      (fun t _ ↦ by simp [u, v', div_eq_mul_inv]) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    refine (integrableOn_sum_exp_div_self s (fun i ↦ c i / a i) a ha hc1).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, u', v, div_eq_mul_inv, neg_mul, mul_neg, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C : ℝ := ∑ i ∈ s, |c i| / (2 * (a i) ^ 2)
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(u * v) t‖ ≤ C * t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, _⟩
      have hnum_le : |u t| ≤ C * t ^ 2 := abs_sum_exp_le_sq_bound s c a ha hc0 hc1 ht0.le
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos ht0]
      calc |u t| * t⁻¹
          ≤ (C * t ^ 2) * t⁻¹ := mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.2 ht0.le)
        _ = C * t := by rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
    have htend : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0' : Tendsto (fun t : ℝ ↦ C * t) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using hc0'.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend)
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    have hu_bound : ∀ᶠ t in atTop, ‖(u * v) t‖ ≤ (∑ i ∈ s, |c i|) * t⁻¹ := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht0 : 0 < t)
      have hule : |u t| ≤ ∑ i ∈ s, |c i| := by
        calc |u t| ≤ ∑ i ∈ s, |c i * Real.exp (-t / a i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ s, |c i| * Real.exp (-t / a i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ ∑ i ∈ s, |c i| * 1 := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hle1 : Real.exp (-t / a i) ≤ 1 := Real.exp_le_one_iff.mpr (by
                  rw [neg_div, neg_nonpos]; exact div_nonneg ht0.le (ha i hi).le)
                exact mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
          _ = ∑ i ∈ s, |c i| := by simp
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right hule (inv_nonneg.2 ht0.le)
    have htend : Tendsto (fun t : ℝ ↦ (∑ i ∈ s, |c i|) * t⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∑ i ∈ s, |c i|)).mul tendsto_inv_atTop_zero
      simpa using h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hu_bound htend)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul huv_deriv hv_deriv huv' hu'v hzero hinfty
  have hlhs : ∫ t in Ioi (0 : ℝ), (∑ i ∈ s, c i * Real.exp (-t / a i)) / t ^ 2 =
      ∫ t in Ioi (0 : ℝ), u t * v' t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [u, v', div_eq_mul_inv]
  have hrhs : ∫ t in Ioi (0 : ℝ), u' t * v t =
      ∑ i ∈ s, (c i / a i) * Real.log (a i) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), u' t * v t =
        ∫ t in Ioi (0 : ℝ), (∑ i ∈ s, (c i / a i) * Real.exp (-t / a i)) / t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [u', v, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, integral_Ioi_sum_exp_div_self s (fun i ↦ c i / a i) a ha hc1]
  rw [hlhs, hibp, sub_self, zero_sub, hrhs]

/-! ### Möbius Ratio Expectations of a Unit-Rate Exponential Random Variable -/

private lemma indicator_Ioi_zero_comp_add (r : ℝ) (g : ℝ → ℝ) :
    (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ g (x + r)) =
      fun x : ℝ ↦ (Ioi r).indicator g (x + r) := by
  ext x
  by_cases hx : (0 : ℝ) < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (by linarith))]
  · have hx' : ¬ r < x + r := by linarith
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show x + r ∉ Ioi r from hx')]

private lemma integrableOn_exp_neg_div_add_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / (x + r)) (Ioi 0) := by
  refine (integral_Ioi_exp_neg.1.const_mul r⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hden : 0 < x + r := add_pos hx hr
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hden.le), div_eq_mul_inv]
  calc Real.exp (-x) * (x + r)⁻¹
      ≤ Real.exp (-x) * r⁻¹ :=
        mul_le_mul_of_nonneg_left ((inv_le_inv₀ hden hr).mpr (by linarith)) (Real.exp_nonneg _)
    _ = r⁻¹ * Real.exp (-x) := mul_comm _ _

private lemma integral_exp_neg_div_add_eq_upperIncompleteGamma {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (x + r) = Real.exp r * Real.upperIncompleteGamma 0 r := by
  let g : ℝ → ℝ := fun t ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)
  have hgam : Real.upperIncompleteGamma 0 r = ∫ t in Ioi r, g t :=
    Real.upperIncompleteGamma_eq_integral hr.le
  have hshift : ∫ x in Ioi (0 : ℝ), g (x + r) = ∫ t in Ioi r, g t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      indicator_Ioi_zero_comp_add r]
    exact integral_add_right_eq_self ((Ioi r).indicator g) r
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (x + r) =
      Real.exp r * ∫ x in Ioi (0 : ℝ), g (x + r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hxr : 0 < x + r := add_pos hx hr
    dsimp only [g]
    rw [zero_sub, Real.rpow_neg_one, div_eq_mul_inv]
    calc Real.exp (-x) * (x + r)⁻¹
        = (Real.exp r * Real.exp (-r)) * (Real.exp (-x) * (x + r)⁻¹) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp r * ((x + r)⁻¹ * (Real.exp (-r) * Real.exp (-x))) := by ring
      _ = Real.exp r * ((x + r)⁻¹ * Real.exp (-(x + r))) := by
            rw [← Real.exp_add]; congr 3; ring
  rw [hcongr, hshift, hgam]

private lemma integrableOn_x_pow_exp_neg (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (k : ℝ) + 1) (c := 1) (a := 0)
    hkpos one_pos le_rfl
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

private lemma integral_x_pow_exp_neg (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k.factorial : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hkpos one_pos
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * x)) =
      ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [Real.rpow_natCast]
  rw [← hcongr, h, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial]

/-- First Möbius expectation for a unit-rate exponential random variable: for `a ≥ 0`, `b ≥ 0`,
and `c > 0`, `∫ x in Ioi 0, exp (-x) * (a * x / (b * x + c))` is finite; when `b = 0` it equals
`a / c`, and when `b > 0` it equals
`(a / b) * (1 - (c / b) * exp (c / b) * Real.upperIncompleteGamma 0 (c / b))`. -/
theorem integral_exp_neg_mul_linear_div_linear {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (a * x / (b * x + c))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (a * x / (b * x + c)) =
        if b = 0 then a / c
        else (a / b) * (1 - (c / b) * Real.exp (c / b) *
          Real.upperIncompleteGamma 0 (c / b)) := by
  have hint_const : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := integral_Ioi_exp_neg.1
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (a * x / (b * x + c))) (Ioi 0) := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hx1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0) := by
        simpa using integrableOn_x_pow_exp_neg 1
      exact IntegrableOn.congr_fun (Integrable.const_mul hx1 (a / c))
        (fun x _ ↦ by simp only [zero_mul, zero_add]; ring) measurableSet_Ioi
    · refine (hint_const.const_mul (a / b)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hden : 0 < b * x + c := add_pos_of_nonneg_of_pos (mul_nonneg hb_pos.le hx.le) hc
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (div_nonneg (mul_nonneg ha hx.le) hden.le))]
      have hratio : a * x / (b * x + c) ≤ a / b := by
        rw [div_le_div_iff₀ hden hb_pos]; nlinarith [ha, hc]
      calc Real.exp (-x) * (a * x / (b * x + c))
          ≤ Real.exp (-x) * (a / b) := mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
        _ = (a / b) * Real.exp (-x) := mul_comm _ _
  refine ⟨hint, ?_⟩
  split_ifs with hb0
  · subst hb0
    have hint_x : ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
      simpa using integral_x_pow_exp_neg 1
    have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (a * x / (0 * x + c)) =
        (a / c) * ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [zero_mul, zero_add]; ring
    rw [hcongr, hint_x, mul_one]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let r : ℝ := c / b
    have hr : 0 < r := div_pos hc hb_pos
    have hsplit : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x) * (a * x / (b * x + c)) =
        (a / b) * (Real.exp (-x) - r * (Real.exp (-x) / (x + r))) := by
      intro x (hx : 0 < x)
      have hden1 : b * x + c ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hb_pos.le hx.le) hc).ne'
      have hden2 : x + r ≠ 0 := (add_pos hx hr).ne'
      dsimp only [r]; field_simp [hb_pos.ne', hden1, hden2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_const_mul,
      integral_sub hint_const ((integrableOn_exp_neg_div_add_Ioi hr).const_mul r),
      integral_Ioi_exp_neg.2, neg_zero, Real.exp_zero, integral_const_mul,
      integral_exp_neg_div_add_eq_upperIncompleteGamma hr]
    dsimp only [r]; ring

/-- Second Möbius expectation for a unit-rate exponential random variable: for `b ≥ 0` and
`c > 0`, `∫ x in Ioi 0, exp (-x) * (a * x / (b * x + c)) ^ 2` is finite; when `b = 0` it equals
`2 * (a / c) ^ 2`, and when `b > 0` it equals `(a / b) ^ 2 * (1 + c / b -
(c / b) * (2 + c / b) * exp (c / b) * Real.upperIncompleteGamma 0 (c / b))`. -/
theorem integral_exp_neg_mul_linear_div_linear_sq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (a * x / (b * x + c)) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (a * x / (b * x + c)) ^ 2 =
        if b = 0 then 2 * (a / c) ^ 2
        else (a / b) ^ 2 * (1 + c / b -
          (c / b) * (2 + c / b) * Real.exp (c / b) *
            Real.upperIncompleteGamma 0 (c / b)) := by
  have hint_const : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := integral_Ioi_exp_neg.1
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (a * x / (b * x + c)) ^ 2) (Ioi 0) := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact IntegrableOn.congr_fun
        (Integrable.const_mul (integrableOn_x_pow_exp_neg 2) ((a / c) ^ 2))
        (fun x _ ↦ by simp only [zero_mul, zero_add]; ring) measurableSet_Ioi
    · refine (hint_const.const_mul ((a / b) ^ 2)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hden : 0 < b * x + c := add_pos_of_nonneg_of_pos (mul_nonneg hb_pos.le hx.le) hc
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      have hratio_sq : (a * x / (b * x + c)) ^ 2 ≤ (a / b) ^ 2 := by
        have hab : |a * x / (b * x + c)| ≤ |a / b| := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hden, abs_of_pos hb_pos]
          calc |a| * x / (b * x + c)
              ≤ |a| * x / (b * x) :=
                div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg a) hx.le)
                  (mul_pos hb_pos hx) (by linarith)
            _ = |a| / b := mul_div_mul_right _ _ hx.ne'
        simpa [sq_abs] using sq_le_sq.mpr hab
      calc Real.exp (-x) * (a * x / (b * x + c)) ^ 2
          ≤ Real.exp (-x) * (a / b) ^ 2 := mul_le_mul_of_nonneg_left hratio_sq (Real.exp_nonneg _)
        _ = (a / b) ^ 2 * Real.exp (-x) := mul_comm _ _
  refine ⟨hint, ?_⟩
  split_ifs with hb0
  · subst hb0
    have hint_x2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-x) = 2 := by
      simpa [Nat.factorial] using integral_x_pow_exp_neg 2
    have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (a * x / (0 * x + c)) ^ 2 =
        (a / c) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [zero_mul, zero_add]; ring
    rw [hcongr, hint_x2, mul_comm]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let r : ℝ := c / b
    have hr : 0 < r := div_pos hc hb_pos
    have hint_gam1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / (x + r)) (Ioi 0) :=
      integrableOn_exp_neg_div_add_Ioi hr
    have hint_gam2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / (x + r) ^ 2) (Ioi 0) := by
      refine (hint_const.const_mul (r ^ 2)⁻¹).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hden : 0 < x + r := add_pos hx hr
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg _)), div_eq_mul_inv]
      calc Real.exp (-x) * ((x + r) ^ 2)⁻¹
          ≤ Real.exp (-x) * (r ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              ((inv_le_inv₀ (sq_pos_of_pos hden) (sq_pos_of_pos hr)).mpr
                (by nlinarith [hx, hr])) (Real.exp_nonneg _)
        _ = (r ^ 2)⁻¹ * Real.exp (-x) := mul_comm _ _
    have hibp_sq :
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (x + r) ^ 2 =
          r⁻¹ - Real.exp r * Real.upperIncompleteGamma 0 r := by
      let u : ℝ → ℝ := fun x ↦ Real.exp (-x)
      let u' : ℝ → ℝ := fun x ↦ -Real.exp (-x)
      let v : ℝ → ℝ := fun x ↦ -(x + r)⁻¹
      let v' : ℝ → ℝ := fun x ↦ ((x + r) ^ 2)⁻¹
      have hu_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x _ ↦ by
        simpa [u, u'] using hasDerivAt_exp_neg_linear 1 x
      have hv_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x (hx : 0 < x) ↦ by
        have hinv := (hasDerivAt_inv (add_pos hx hr).ne').comp x ((hasDerivAt_id x).add_const r)
        have hinv' : HasDerivAt (fun t : ℝ ↦ -(t + r)⁻¹) (-(-((x + r) ^ 2)⁻¹ * 1)) x :=
          hinv.neg
        simpa [v, v'] using hinv'
      have huv' : IntegrableOn (u * v') (Ioi 0) :=
        hint_gam2.congr_fun (fun x _ ↦ by simp [u, v', div_eq_mul_inv]) measurableSet_Ioi
      have hu'v : IntegrableOn (u' * v) (Ioi 0) :=
        hint_gam1.congr_fun (fun x _ ↦ by simp [u', v, div_eq_mul_inv]) measurableSet_Ioi
      have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 (-r⁻¹)) := by
        have hadd0 : 0 + r ≠ 0 := by simpa using hr.ne'
        have hcont : ContinuousAt (u * v) 0 :=
          ((Continuous.rexp (by fun_prop)).continuousAt).mul
            (((continuousAt_id.add continuousAt_const).inv₀ hadd0).neg)
        have hval : (u * v) 0 = -r⁻¹ := by simp [u, v]
        exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
        have hv_tend : Tendsto (fun x : ℝ ↦ -(x + r)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop r tendsto_id)).neg
        have hmul : Tendsto (fun x : ℝ ↦ u x * v x) atTop (𝓝 (0 * 0)) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.mul hv_tend
        simpa [Pi.mul_def] using hmul
      have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu_deriv hv_deriv huv' hu'v hzero hinfty
      have hlhs : ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (x + r) ^ 2 =
          ∫ x in Ioi (0 : ℝ), u x * v' x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [u, v', div_eq_mul_inv]
      have hrhs : ∫ x in Ioi (0 : ℝ), u' x * v x =
          Real.exp r * Real.upperIncompleteGamma 0 r := by
        have hcongr : ∫ x in Ioi (0 : ℝ), u' x * v x =
            ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (x + r) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [u', v, div_eq_mul_inv]
        rw [hcongr, integral_exp_neg_div_add_eq_upperIncompleteGamma hr]
      rw [hlhs, hibp, zero_sub, neg_neg, hrhs]
    have hsplit : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x) * (a * x / (b * x + c)) ^ 2 =
        (a / b) ^ 2 * (Real.exp (-x) - 2 * r * (Real.exp (-x) / (x + r)) +
          r ^ 2 * (Real.exp (-x) / (x + r) ^ 2)) := by
      intro x (hx : 0 < x)
      have hden1 : b * x + c ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hb_pos.le hx.le) hc).ne'
      have hden2 : x + r ≠ 0 := (add_pos hx hr).ne'
      dsimp only [r]; field_simp [hb_pos.ne', hden1, hden2]; ring
    have h12 : IntegrableOn
        (fun x : ℝ ↦ Real.exp (-x) - 2 * r * (Real.exp (-x) / (x + r))) (Ioi 0) :=
      hint_const.sub (hint_gam1.const_mul (2 * r))
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_const_mul,
      integral_add h12 (hint_gam2.const_mul (r ^ 2)),
      integral_sub hint_const (hint_gam1.const_mul (2 * r)),
      integral_Ioi_exp_neg.2, neg_zero, Real.exp_zero, integral_const_mul, integral_const_mul,
      integral_exp_neg_div_add_eq_upperIncompleteGamma hr, hibp_sq]
    dsimp only [r]; field_simp [hb_pos.ne', hc.ne']; ring

end Papers.arxiv_2108_03721
