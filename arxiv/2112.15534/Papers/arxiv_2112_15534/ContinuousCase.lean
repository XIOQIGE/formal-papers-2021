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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2112_15534.ParetoFront

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous Distribution Formulas and Fixed-Dimension Asymptotics

This module formalizes Section 3.1 ("Continuous distribution") of Royi Jacobovic and Or Zuk's
preprint *A phase transition for the probability of being a maximum among random vectors with
general iid coordinates* (`arXiv:2112.15534`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.15534».paretoProb_uniform_eq_integral`: Fubini integral representation
  `p_{k,n} = ∫ (1 - ∏_{r=1}^k x_r)^{n-1} dx` over `[0, 1]^k` for the standard uniform law.
- `Papers.«arxiv-2112.15534».paretoProb_uniform_eq_combSum`,
  `Papers.«arxiv-2112.15534».paretoProb_eq_combSum_of_nullSingletonClass`: alternating
  combinatorial sum formula for `p_{k,n}` on the standard uniform law and any atomless real
  probability law (`NullSingletonClass μ`).
- `Papers.«arxiv-2112.15534».paretoProb_uniform_one_left`,
  `Papers.«arxiv-2112.15534».paretoProb_one_left_of_nullSingletonClass`,
  `Papers.«arxiv-2112.15534».paretoProb_uniform_recurrence`,
  `Papers.«arxiv-2112.15534».paretoProb_recurrence_of_nullSingletonClass`: the `k = 1` base
  identity `p_{1,n} = 1/n` and the recurrence `p_{k+1,n} = (1/n) ∑_{u=1}^n p_{k,u}`.
- `Papers.«arxiv-2112.15534».orderedTupleFinset`,
  `Papers.«arxiv-2112.15534».paretoProb_uniform_eq_orderedSum`,
  `Papers.«arxiv-2112.15534».paretoProb_eq_orderedSum_of_nullSingletonClass`: the finite set of
  monotone `ℕ`-tuples in `{1, ..., n}^{k-1}` and the ordered-tuple reciprocal product formula
  for `k ≥ 2`.
- `Papers.«arxiv-2112.15534».tendsto_paretoProb_uniform_div_log_pow`,
  `Papers.«arxiv-2112.15534».tendsto_paretoProb_div_log_pow_of_nullSingletonClass`: fixed-dimension
  asymptotics `p_{k,n} ~ (log n)^{k-1} / (n (k-1)!)` as `n → ∞` for `k ≥ 1`.

## Source correspondence

`ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`), Section 3.1 ("Continuous
distribution"):
- Fubini integral representation: `paretoProb_uniform_eq_integral`.
- Alternating binomial sum formula: `paretoProb_uniform_eq_combSum`,
  `paretoProb_eq_combSum_of_nullSingletonClass`.
- Recurrence relation and `k = 1` case: `paretoProb_uniform_one_left`,
  `paretoProb_one_left_of_nullSingletonClass`, `paretoProb_uniform_recurrence`,
  `paretoProb_recurrence_of_nullSingletonClass`.
- Ordered-tuple formula (`U_{k,n}`): `orderedTupleFinset`, `paretoProb_uniform_eq_orderedSum`,
  `paretoProb_eq_orderedSum_of_nullSingletonClass`.
- Fixed-dimension asymptotic `p_{k,n} ~ (log n)^{k-1} / (n (k-1)!)`:
  `tendsto_paretoProb_uniform_div_log_pow`, `tendsto_paretoProb_div_log_pow_of_nullSingletonClass`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2112_15534

/-! ### 1. Integral Representation and Combinatorial Formula -/

section IntegralAndCombSum

private lemma measurePreserving_uncurry_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (fun (f : Fin m → Fin k → ℝ) (p : Fin m × Fin k) ↦ f p.1 p.2)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ μ)
      (Measure.pi fun _ : Fin m × Fin k ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1), (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre :
      (fun (f : Fin m → Fin k → ℝ) (p : Fin m × Fin k) ↦ f p.1 p.2) ⁻¹' Set.pi univ s =
        Set.pi univ (fun i : Fin m ↦ Set.pi univ (fun r : Fin k ↦ s (i, r))) := by
    ext f
    simp [Set.mem_pi]
  rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs),
    hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin m × Fin k ↦ μ (s p)).symm

private lemma paretoProb_succ_eq_integral_ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k N : ℕ) :
    paretoProb μ k (N + 1) =
      ∫ y₀ : Fin k → ℝ, (1 - ∏ r : Fin k, μ.real (Ici (y₀ r))) ^ N
        ∂(Measure.pi fun _ : Fin k ↦ μ) := by
  let νk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let PN : Measure (Fin N → Fin k → ℝ) := Measure.pi fun _ : Fin N ↦ νk
  let P1N : Measure (Fin (N + 1) → Fin k → ℝ) := Measure.pi fun _ : Fin (N + 1) ↦ νk
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → ℝ) 0).symm
  have heSplit : MeasurePreserving eSplit (νk.prod PN) P1N :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ νk) 0).symm
  let Φ : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → Fin (N + 1) × Fin k → ℝ :=
    fun z p ↦ eSplit z p.1 p.2
  have hΦ : MeasurePreserving Φ (νk.prod PN) (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ μ) :=
    (measurePreserving_uncurry_pi μ (N + 1) k).comp heSplit
  let S : Set ((Fin k → ℝ) × (Fin N → Fin k → ℝ)) :=
    {z | ∀ j : Fin N, ¬ (z.1 ≤ z.2 j)}
  have hpre : Φ ⁻¹' {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} = S := by
    ext ⟨y₀, y⟩
    have he₀ : eSplit (y₀, y) 0 = y₀ := by
      simp [eSplit]
    have he_succ : ∀ j : Fin N, eSplit (y₀, y) j.succ = y j := fun j ↦ by
      simp [eSplit]
    simp only [mem_preimage, mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, S]
    constructor
    · intro h j hle
      refine h j.succ (Fin.succ_ne_zero j) ?_
      change eSplit (y₀, y) 0 ≤ eSplit (y₀, y) j.succ
      simpa [he₀, he_succ j] using hle
    · intro h i hi hle
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j =>
        refine h j ?_
        simpa [Φ, he₀, he_succ j] using hle
  have hm0 : MeasurableSet {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} :=
    measurableSet_mem_paretoSet (N + 1) k ⟨0, Nat.succ_pos N⟩
  have hS_meas : MeasurableSet S := by
    rw [← hpre]
    exact hm0.preimage hΦ.measurable
  rw [paretoProb_def, dite_eq_left (Nat.succ_pos N),
    ← hΦ.measureReal_preimage hm0.nullMeasurableSet, hpre, ← integral_indicator_one hS_meas]
  have hint : Integrable (S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ))
      (νk.prod PN) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
  dsimp only
  have hslice_eq :
      (fun y : Fin N → Fin k → ℝ ↦
          S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ) (y₀, y)) =
        (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}).indicator 1 := by
    classical
    ext y
    rw [indicator_apply, indicator_apply]
    simp [S]
  have hslice_meas :
      MeasurableSet (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}) := by
    have hset : {z : Fin k → ℝ | y₀ ≤ z} = Set.pi univ (fun r : Fin k ↦ Ici (y₀ r)) := by
      ext z
      simp [Pi.le_def]
    have hm : MeasurableSet {z : Fin k → ℝ | y₀ ≤ z} := by
      rw [hset]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
    exact MeasurableSet.univ_pi fun _ ↦ hm.compl
  rw [hslice_eq, integral_indicator_one hslice_meas, measureReal_def, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  have hset : {z : Fin k → ℝ | y₀ ≤ z} = Set.pi univ (fun r : Fin k ↦ Ici (y₀ r)) := by
    ext z
    simp [Pi.le_def]
  have hm : MeasurableSet {z : Fin k → ℝ | y₀ ≤ z} := by
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  rw [← measureReal_def, show {z : Fin k → ℝ | ¬ (y₀ ≤ z)} = {z : Fin k → ℝ | y₀ ≤ z}ᶜ from rfl,
    probReal_compl_eq_one_sub hm, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private def oneSubEquiv : ℝ ≃ᵐ ℝ where
  toFun t := 1 - t
  invFun t := 1 - t
  left_inv t := sub_sub_cancel 1 t
  right_inv t := sub_sub_cancel 1 t
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma measurePreserving_one_sub_uniform :
    MeasurePreserving oneSubEquiv
      (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1) := by
  have hmeas : Measurable (oneSubEquiv : ℝ → ℝ) := oneSubEquiv.measurable
  refine ⟨hmeas, ?_⟩
  have hpre : (oneSubEquiv : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [oneSubEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  nth_rw 1 [← hpre]
  rw [← Measure.restrict_map hmeas measurableSet_Ioo]
  change ((volume.map (fun t : ℝ ↦ 1 - t)).restrict (Ioo (0 : ℝ) 1)) =
    volume.restrict (Ioo (0 : ℝ) 1)
  rw [(volume.measurePreserving_sub_left 1).map_eq]

private def oneSubPiEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun x r := 1 - x r
  invFun x r := 1 - x r
  left_inv x := funext fun r ↦ sub_sub_cancel 1 (x r)
  right_inv x := funext fun r ↦ sub_sub_cancel 1 (x r)
  measurable_toFun := measurable_pi_iff.mpr fun r ↦ measurable_const.sub (measurable_pi_apply r)
  measurable_invFun := measurable_pi_iff.mpr fun r ↦ measurable_const.sub (measurable_pi_apply r)

private lemma measurePreserving_oneSubPiEquiv (k : ℕ) :
    MeasurePreserving (oneSubPiEquiv k)
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1)
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  refine ⟨(oneSubPiEquiv k).measurable, ?_⟩
  have hsf : ∀ r : Fin k, SigmaFinite
      ((TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ 1 - t)) := fun _ ↦ by
    change SigmaFinite ((TauCeti.Probability.uniformMeasure 0 1).map oneSubEquiv)
    rw [measurePreserving_one_sub_uniform.map_eq]
    infer_instance
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1)
    (f := fun _ (t : ℝ) ↦ 1 - t)
    (fun _ : Fin k ↦ (measurable_const.sub measurable_id).aemeasurable)
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ 1 - t) =
      TauCeti.Probability.uniformMeasure 0 1 := measurePreserving_one_sub_uniform.map_eq
  simpa [oneSubPiEquiv, hmap] using hpi

/-- **Integral formula for the continuous case**: for `1 ≤ n`, the strong Pareto probability for
the standard uniform law on `(0, 1]` equals
`∫ x : Fin k → ℝ, (1 - ∏ r, x r) ^ (n - 1) ∂(Measure.pi fun _ ↦ uniformMeasure 0 1)`. -/
theorem paretoProb_uniform_eq_integral (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n =
      ∫ x : Fin k → ℝ, (1 - ∏ r : Fin k, x r) ^ (n - 1)
        ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ N =>
    rw [paretoProb_succ_eq_integral_ici (TauCeti.Probability.uniformMeasure 0 1) k N,
      Nat.succ_sub_one]
    have hae_Ioo : ∀ᵐ y₀ ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1),
        ∀ r : Fin k, y₀ r ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_all_iff]
      have hmem : ∀ᵐ t ∂(TauCeti.Probability.uniformMeasure 0 1), t ∈ Ioo (0 : ℝ) 1 := by
        rw [uniformMeasure_zero_one_eq_restrict_Ioo]
        exact ae_restrict_mem measurableSet_Ioo
      exact fun r ↦ (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) (i := r)).eventually hmem
    have hcongr :
        ∫ y₀ : Fin k → ℝ,
            (1 - ∏ r : Fin k, (TauCeti.Probability.uniformMeasure 0 1).real (Ici (y₀ r))) ^ N
            ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) =
          ∫ y₀ : Fin k → ℝ, (1 - ∏ r : Fin k, (1 - y₀ r)) ^ N
            ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) := by
      refine integral_congr_ae (hae_Ioo.mono fun y₀ hy₀ ↦ ?_)
      refine congrArg (· ^ N) (congrArg (1 - ·) (Finset.prod_congr rfl fun r _ ↦ ?_))
      have hr := hy₀ r
      rw [measureReal_def, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hr.1.le,
        sub_zero, div_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2.le)]
    rw [hcongr]
    simpa [oneSubPiEquiv] using (measurePreserving_oneSubPiEquiv k).integral_comp'
      (fun x : Fin k → ℝ ↦ (1 - ∏ r : Fin k, x r) ^ N)

private lemma integral_pow_uniform (j : ℕ) :
    ∫ t : ℝ, t ^ j ∂(TauCeti.Probability.uniformMeasure 0 1) = ((j + 1 : ℕ) : ℝ)⁻¹ := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    integral_pow, zero_pow (Nat.succ_ne_zero j), one_pow, sub_zero, one_div]
  norm_cast

private lemma integrable_prod_pow_uniform (k j : ℕ) :
    Integrable (fun x : Fin k → ℝ ↦ ∏ r : Fin k, (x r) ^ j)
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  refine MeasureTheory.Integrable.fintype_prod (fun _ ↦ ?_)
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  exact (continuousOn_pow j).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- **Exact combinatorial formula for the uniform case**: for `k : ℕ` and `1 ≤ n`,
`p_{k,n} = ∑ u ∈ Icc 1 n, C(n - 1, u - 1) * (-1) ^ (u - 1) / u ^ k`. -/
theorem paretoProb_uniform_eq_combSum (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n =
      ∑ u ∈ Finset.Icc 1 n, ((n - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k := by
  rw [paretoProb_uniform_eq_integral k hn]
  have hexp : ∀ x : Fin k → ℝ, (1 - ∏ r : Fin k, x r) ^ (n - 1) =
      ∑ j ∈ Finset.range n,
        (((n - 1).choose j : ℝ) * (-1 : ℝ) ^ j) * ∏ r : Fin k, (x r) ^ j := fun x ↦ by
    rw [sub_eq_neg_add, add_pow]
    have hrange : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hrange]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Finset.prod_pow]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_prod_pow_uniform k j).const_mul _]
  have heval : ∀ j : ℕ,
      ∫ x : Fin k → ℝ, (((n - 1).choose j : ℝ) * (-1 : ℝ) ^ j) * ∏ r : Fin k, (x r) ^ j
          ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ((n - 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ k := fun j ↦ by
    rw [integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_pow (f := fun t : ℝ ↦ t ^ j),
      Fintype.card_fin, integral_pow_uniform, inv_pow, div_eq_mul_inv]
  simp_rw [heval]
  have hshift := Finset.sum_Ico_add'
    (fun u : ℕ ↦ ((n - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k) 0 n 1
  simp only [zero_add, Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel,
    ← Finset.range_eq_Ico] at hshift
  exact hshift

/-- **Exact combinatorial formula for atomless laws**: for every atomless real probability measure
`μ` (`NullSingletonClass μ`) and every `k : ℕ`, `1 ≤ n`,
`paretoProb μ k n = ∑ u ∈ Icc 1 n, C(n - 1, u - 1) * (-1) ^ (u - 1) / u ^ k`. -/
theorem paretoProb_eq_combSum_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb μ k n =
      ∑ u ∈ Finset.Icc 1 n, ((n - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k := by
  rw [paretoProb_eq_uniform_of_nullSingletonClass μ k n]
  exact paretoProb_uniform_eq_combSum k hn

end IntegralAndCombSum

/-! ### 2. Recurrence Relation and Ordered-Tuple Formula -/

section RecurrenceAndOrderedTuple

/-- **Base case `k = 1`**: for `1 ≤ n`, `paretoProb (uniformMeasure 0 1) 1 n = (n : ℝ)⁻¹`. -/
theorem paretoProb_uniform_one_left {n : ℕ} (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) 1 n = (n : ℝ)⁻¹ := by
  rw [paretoProb_uniform_eq_integral 1 hn]
  have hprod : ∀ x : Fin 1 → ℝ, (1 - ∏ r : Fin 1, x r) ^ (n - 1) = (1 - x 0) ^ (n - 1) :=
    fun x ↦ by simp
  simp_rw [hprod]
  have hint :
      ∫ x : Fin 1 → ℝ, (1 - x 0) ^ (n - 1)
          ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∫ t : ℝ, (1 - t) ^ (n - 1) ∂(TauCeti.Probability.uniformMeasure 0 1) :=
    MeasureTheory.integral_comp_eval (ι := Fin 1) (X := fun _ ↦ ℝ)
      (μ := fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) (i := 0)
      (f := fun t : ℝ ↦ (1 - t) ^ (n - 1))
      (((continuous_const.sub continuous_id).pow (n - 1)).aestronglyMeasurable)
  have hsym :
      ∫ t : ℝ, (1 - t) ^ (n - 1) ∂(TauCeti.Probability.uniformMeasure 0 1) =
        ∫ t : ℝ, t ^ (n - 1) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    simpa [oneSubEquiv] using
      measurePreserving_one_sub_uniform.integral_comp' (fun t : ℝ ↦ t ^ (n - 1))
  rw [hint, hsym, integral_pow_uniform, Nat.sub_add_cancel hn]

/-- **Recurrence relation**: for `k : ℕ` and `1 ≤ n`,
`p_{k + 1, n} = n⁻¹ * ∑ u ∈ Icc 1 n, p_{k, u}`. -/
theorem paretoProb_uniform_recurrence (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) (k + 1) n =
      (n : ℝ)⁻¹ *
        ∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u := by
  rw [paretoProb_uniform_eq_combSum (k + 1) hn]
  have hrhs :
      ∑ v ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k v =
        ∑ v ∈ Finset.Icc 1 n, ∑ u ∈ Finset.Icc 1 v,
          ((v - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact paretoProb_uniform_eq_combSum k (Finset.mem_Icc.mp hv).1
  rw [hrhs]
  have hfilter1 : ∀ v ∈ Finset.Icc 1 n,
      ∑ u ∈ Finset.Icc 1 v, ((v - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k =
        ∑ u ∈ Finset.Icc 1 n, if u ≤ v then
          ((v - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k else 0 := by
    intro v hv
    have hv_le : v ≤ n := (Finset.mem_Icc.mp hv).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hv_le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [Finset.sum_congr rfl hfilter1, Finset.sum_comm]
  have hfilter2 : ∀ u ∈ Finset.Icc 1 n,
      (∑ v ∈ Finset.Icc 1 n, if u ≤ v then
          ((v - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k else 0) =
        (n.choose u : ℝ) * ((-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 n).filter (u ≤ ·) = Finset.Icc u n := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hvn⟩, huv⟩ ↦ ⟨huv, hvn⟩, fun ⟨huv, hvn⟩ ↦ ⟨⟨hu1.trans huv, hvn⟩, huv⟩⟩
    rw [hset]
    have hmul :
        ∑ v ∈ Finset.Icc u n, ((v - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k =
          (∑ v ∈ Finset.Icc u n, ((v - 1).choose (u - 1) : ℝ)) *
            ((-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hmul]
    congr 1
    have hshift :
        ∑ v ∈ Finset.Icc u n, ((v - 1).choose (u - 1) : ℝ) =
          ((∑ m ∈ Finset.Icc (u - 1) (n - 1), m.choose (u - 1) : ℕ) : ℝ) := by
      push_cast
      have hs := Finset.sum_Ico_add' (fun m ↦ ((m - 1).choose (u - 1) : ℝ)) (u - 1) n 1
      rw [Nat.sub_add_cancel hu1, Finset.Ico_add_one_right_eq_Icc] at hs
      rw [← Finset.Ico_add_one_right_eq_Icc (u - 1) (n - 1), Nat.sub_add_cancel hn]
      simpa only [Nat.add_sub_cancel] using hs.symm
    rw [hshift, Nat.sum_Icc_choose (n - 1) (u - 1), Nat.sub_add_cancel hn,
      Nat.sub_add_cancel hu1]
  rw [Finset.sum_congr rfl hfilter2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_pos : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbinom : (n : ℝ) * ((n - 1).choose (u - 1) : ℝ) = (n.choose u : ℝ) * (u : ℝ) := by
    exact_mod_cast (by
      simpa only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hu1] using
        Nat.add_one_mul_choose_eq (n - 1) (u - 1))
  have hdiv : (n : ℝ)⁻¹ * (n.choose u : ℝ) = ((n - 1).choose (u - 1) : ℝ) / (u : ℝ) := by
    rw [eq_div_iff hu_pos, mul_assoc, ← hbinom]
    field_simp [hn_pos]
  calc
    ((n - 1).choose (u - 1) : ℝ) * (-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ (k + 1)
      = (((n - 1).choose (u - 1) : ℝ) / (u : ℝ)) * ((-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k) := by
        rw [pow_succ]; ring
    _ = (n : ℝ)⁻¹ * ((n.choose u : ℝ) * ((-1 : ℝ) ^ (u - 1) / (u : ℝ) ^ k)) := by
        rw [← hdiv, mul_assoc]

/-- The finite set of monotone tuples `u : Fin (k - 1) → ℕ` with entries in `{1, ..., n}`. -/
def orderedTupleFinset (k n : ℕ) : Finset (Fin (k - 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k - 1) ↦ Finset.Icc 1 n).filter Monotone

/-- Definitional unfolding of `orderedTupleFinset`. -/
theorem orderedTupleFinset_def (k n : ℕ) :
    orderedTupleFinset k n =
      (Fintype.piFinset fun _ : Fin (k - 1) ↦ Finset.Icc 1 n).filter Monotone := rfl

/-- Membership characterization for `orderedTupleFinset`. -/
@[simp, grind =]
theorem mem_orderedTupleFinset_iff (k n : ℕ) (u : Fin (k - 1) → ℕ) :
    u ∈ orderedTupleFinset k n ↔ (∀ j, 1 ≤ u j ∧ u j ≤ n) ∧ Monotone u := by
  rw [orderedTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

private lemma paretoProb_uniform_eq_orderedSum_add_two (m n : ℕ) (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) (m + 2) n =
      (n : ℝ)⁻¹ * ∑ u ∈ orderedTupleFinset (m + 2) n,
        (∏ j : Fin ((m + 2) - 1), (u j : ℝ))⁻¹ := by
  induction m generalizing n with
  | zero =>
    rw [paretoProb_uniform_recurrence 1 hn]
    congr 1
    have h1 : ∀ u ∈ Finset.Icc 1 n,
        paretoProb (TauCeti.Probability.uniformMeasure 0 1) 1 u = (u : ℝ)⁻¹ :=
      fun u hu ↦ paretoProb_uniform_one_left (Finset.mem_Icc.mp hu).1
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_bij (fun (u : ℕ) _ ↦ (fun _ : Fin 1 ↦ u)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_orderedTupleFinset_iff]
      exact ⟨fun _ ↦ Finset.mem_Icc.mp hu, monotone_const⟩
    · intro u₁ _ u₂ _ h
      exact congrFun h 0
    · intro w hw
      rw [mem_orderedTupleFinset_iff] at hw
      refine ⟨w 0, Finset.mem_Icc.mpr (hw.1 0), ?_⟩
      ext j
      rw [Subsingleton.elim j 0]
    · intro u _
      simp
  | succ m ih =>
    rw [paretoProb_uniform_recurrence (m + 2) hn]
    congr 1
    have hih : ∀ u ∈ Finset.Icc 1 n,
        paretoProb (TauCeti.Probability.uniformMeasure 0 1) (m + 2) u =
          (u : ℝ)⁻¹ * ∑ v ∈ orderedTupleFinset (m + 2) u,
            (∏ j : Fin (m + 1), (v j : ℝ))⁻¹ := fun u hu ↦
      ih u (Finset.mem_Icc.mp hu).1
    rw [Finset.sum_congr rfl hih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ _ : ℕ, (Fin (m + 1) → ℕ)) _ ↦
        (Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1 : Fin (m + 2) → ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨u, v⟩
      dsimp only at hp ⊢
      rw [Finset.mem_sigma, Finset.mem_Icc, mem_orderedTupleFinset_iff] at hp
      rcases hp with ⟨⟨hu1, hun⟩, hv_bdd, hv_mono⟩
      rw [mem_orderedTupleFinset_iff]
      refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · induction j using Fin.lastCases with
        | last => simpa using ⟨hu1, hun⟩
        | cast i => simpa using ⟨(hv_bdd i).1, (hv_bdd i).2.trans hun⟩
      · induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => simp
          | cast i => exact absurd hab (not_le.mpr (Fin.castSucc_lt_last i))
        | cast i =>
          induction b using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact (hv_bdd i).2
          | cast j =>
            simp only [Fin.snoc_castSucc]
            exact hv_mono (Fin.castSucc_le_castSucc_iff.mp hab)
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨u₁, v₁⟩
      rcases p₂ with ⟨u₂, v₂⟩
      dsimp only at h
      have hu : u₁ = u₂ := by
        simpa using congrFun h (Fin.last (m + 1))
      subst hu
      have hv : v₁ = v₂ := by
        ext j
        simpa using congrFun h j.castSucc
      subst hv
      rfl
    · intro w hw
      rw [mem_orderedTupleFinset_iff] at hw
      rcases hw with ⟨hw_bdd, hw_mono⟩
      let u := w (Fin.last (m + 1))
      let v : Fin (m + 1) → ℕ := fun j ↦ w j.castSucc
      refine ⟨⟨u, v⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, mem_orderedTupleFinset_iff]
        refine ⟨hw_bdd (Fin.last (m + 1)), fun j ↦ ⟨(hw_bdd j.castSucc).1, ?_⟩, fun i j hij ↦ ?_⟩
        · exact hw_mono (Fin.le_last j.castSucc)
        · exact hw_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
      · ext j
        induction j using Fin.lastCases with
        | last => simp [u]
        | cast i => simp [v]
    · intro p _
      rcases p with ⟨u, v⟩
      dsimp only
      change (u : ℝ)⁻¹ * (∏ j : Fin (m + 1), (v j : ℝ))⁻¹ =
        (∏ j : Fin (m + 2), ((Fin.snoc (α := fun _ ↦ ℕ) v u j : ℕ) : ℝ))⁻¹
      rw [Fin.prod_univ_castSucc (n := m + 1)]
      simp only [Fin.snoc_castSucc, mul_inv_rev]
      have hsl : Fin.snoc (α := fun _ ↦ ℕ) v u (Fin.last (m + 1)) = u := by
        simp [Fin.snoc]
      rw [hsl]

/-- **Ordered-tuple formula**: for `2 ≤ k` and `1 ≤ n`,
`p_{k,n} = n⁻¹ * ∑ u ∈ orderedTupleFinset k n, (∏ j : Fin (k - 1), (u j : ℝ))⁻¹`. -/
theorem paretoProb_uniform_eq_orderedSum {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n =
      (n : ℝ)⁻¹ * ∑ u ∈ orderedTupleFinset k n, (∏ j : Fin (k - 1), (u j : ℝ))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact paretoProb_uniform_eq_orderedSum_add_two m n hn

/-- **Base case `k = 1` for atomless laws**: for every atomless real probability measure `μ`
(`NullSingletonClass μ`) and `1 ≤ n`, `paretoProb μ 1 n = (n : ℝ)⁻¹`. -/
theorem paretoProb_one_left_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : 1 ≤ n) :
    paretoProb μ 1 n = (n : ℝ)⁻¹ := by
  rw [paretoProb_eq_uniform_of_nullSingletonClass μ 1 n]
  exact paretoProb_uniform_one_left hn

/-- **Recurrence relation for atomless laws**: for every atomless real probability measure `μ`
(`NullSingletonClass μ`), `k : ℕ`, and `1 ≤ n`,
`paretoProb μ (k + 1) n = n⁻¹ * ∑ u ∈ Icc 1 n, paretoProb μ k u`. -/
theorem paretoProb_recurrence_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    paretoProb μ (k + 1) n = (n : ℝ)⁻¹ * ∑ u ∈ Finset.Icc 1 n, paretoProb μ k u := by
  rw [paretoProb_eq_uniform_of_nullSingletonClass μ (k + 1) n]
  simp_rw [paretoProb_eq_uniform_of_nullSingletonClass μ k]
  exact paretoProb_uniform_recurrence k hn

/-- **Ordered-tuple formula for atomless laws**: for every atomless real probability measure `μ`
(`NullSingletonClass μ`) and `2 ≤ k`, `1 ≤ n`,
`paretoProb μ k n = n⁻¹ * ∑ u ∈ orderedTupleFinset k n, (∏ j : Fin (k - 1), (u j : ℝ))⁻¹`. -/
theorem paretoProb_eq_orderedSum_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    paretoProb μ k n =
      (n : ℝ)⁻¹ * ∑ u ∈ orderedTupleFinset k n, (∏ j : Fin (k - 1), (u j : ℝ))⁻¹ := by
  rw [paretoProb_eq_uniform_of_nullSingletonClass μ k n]
  exact paretoProb_uniform_eq_orderedSum hk hn

end RecurrenceAndOrderedTuple

/-! ### 3. Fixed-Dimension Asymptotics -/

section FixedDimensionAsymptotics

private lemma antitoneOn_log_pow_div (m : ℕ) :
    AntitoneOn (fun x : ℝ ↦ (Real.log x) ^ m / x) (Set.Ici (Real.exp (m : ℝ))) := by
  let D : Set ℝ := Set.Ici (Real.exp (m : ℝ))
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ m / x
  have hD_pos : ∀ x ∈ D, 0 < x := fun x hx ↦ (Real.exp_pos _).trans_le hx
  have hcont : ContinuousOn f D := by
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx ↦ (hD_pos x hx).ne')
    exact (Real.continuousOn_log.mono fun x hx ↦ (hD_pos x hx).ne').pow m
  let f' : ℝ → ℝ := fun x ↦
    (((m : ℝ) * (Real.log x) ^ (m - 1) * x⁻¹) * x - (Real.log x) ^ m * 1) / x ^ 2
  have hderiv : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x := fun x hx ↦ by
    have hxD : x ∈ D := interior_subset hx
    have hx_ne : x ≠ 0 := (hD_pos x hxD).ne'
    have hlog : HasDerivAt (fun t ↦ (Real.log t) ^ m)
        ((m : ℝ) * (Real.log x) ^ (m - 1) * x⁻¹) x :=
      (Real.hasDerivAt_log hx_ne).pow m
    exact (hlog.div (hasDerivAt_id x) hx_ne).hasDerivWithinAt
  have hnonpos : ∀ x ∈ interior D, f' x ≤ 0 := fun x hx ↦ by
    have hxD : x ∈ D := interior_subset hx
    have hx0 : 0 < x := hD_pos x hxD
    have hlog_ge : (m : ℝ) ≤ Real.log x := by
      rwa [Real.le_log_iff_exp_le hx0]
    have hlog_nn : 0 ≤ Real.log x := (Nat.cast_nonneg m).trans hlog_ge
    dsimp only [f']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    cases m with
    | zero =>
      simp
    | succ m' =>
      have h1 : ((m' + 1 : ℕ) : ℝ) * Real.log x ^ m' * x⁻¹ * x =
          ((m' + 1 : ℕ) : ℝ) * Real.log x ^ m' := by
        field_simp [hx0.ne']
      have h2 : Real.log x ^ (m' + 1) * 1 = Real.log x * Real.log x ^ m' := by
        rw [pow_succ', mul_one]
      rw [Nat.add_sub_cancel, h1, h2, ← sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_ge) (pow_nonneg hlog_nn m')
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont hderiv hnonpos

private lemma tendsto_sum_log_pow_div_nat (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (∑ u ∈ Finset.Icc 2 n, (Real.log u) ^ m / (u : ℝ)) /
        ((Real.log n) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ m / x
  let F : ℝ → ℝ := fun x ↦ (Real.log x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  let M : ℕ := max 2 ⌈Real.exp (m : ℝ)⌉₊
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hM_exp : Real.exp (m : ℝ) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hanti : AntitoneOn f (Set.Ici (M : ℝ)) :=
    (antitoneOn_log_pow_div m).mono (Set.Ici_subset_Ici.mpr hM_exp)
  have hint_eval : ∀ n : ℕ, M ≤ n → ∫ x in (M : ℝ)..(n : ℝ), f x = F n - F M := fun n hn ↦ by
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
    have hcont : ContinuousOn f (uIcc (M : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le hMn]
      have hlog : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ m) (Set.Icc (M : ℝ) (n : ℝ)) :=
        (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (M : ℝ) (n : ℝ)) ↦
          (hM0.trans_le hx.1).ne').pow m
      exact hlog.div continuousOn_id (fun x hx ↦ (hM0.trans_le hx.1).ne')
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) hcont.intervalIntegrable
    rw [Set.uIcc_of_le hMn] at hx
    have hx_ne : x ≠ 0 := (hM0.trans_le hx.1).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hd : HasDerivAt F ((((m + 1 : ℕ) : ℝ) * (Real.log x) ^ m * x⁻¹) /
        ((m + 1 : ℕ) : ℝ)) x := ((Real.hasDerivAt_log hx_ne).pow (m + 1)).div_const _
    refine hd.congr_deriv ?_
    dsimp only [f]
    field_simp [hm1, hx_ne]
  let C : ℝ := ∑ u ∈ Finset.Ico 2 M, f u
  have hF_tendsto : Tendsto (fun n : ℕ ↦ F n) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ ↦ (Real.log n) ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hlog
    exact hpow.atTop_div_const (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
  have hlo : ∀ n : ℕ, M ≤ n →
      1 - F M / F n ≤ (∑ u ∈ Finset.Icc 2 n, f u) / F n := fun n hn ↦ by
    have hn2 : 2 ≤ n := hM2.trans hn
    have hFn : 0 < F n := by
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      dsimp only [F]
      positivity
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun u hu ↦ by
      have hu2 : 2 ≤ u := (Finset.mem_Ico.mp hu).1
      have hlog : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u))
      dsimp only [f]
      positivity
    have hsplit : ∑ u ∈ Finset.Icc 2 n, f u =
        C + ∑ u ∈ Finset.Icc M n, f u := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
      exact (Finset.sum_Ico_consecutive (fun u : ℕ ↦ f u) hM2 (hn.trans (Nat.le_succ n))).symm
    have hIcc_ge : ∑ u ∈ Finset.Ico M n, f u ≤ ∑ u ∈ Finset.Icc M n, f u := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun u hu _ ↦ ?_
      have hu2 : 2 ≤ u := hM2.trans (Finset.mem_Icc.mp hu).1
      have hlog : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u))
      dsimp only [f]
      positivity
    have hcmp : F n - F M ≤ ∑ u ∈ Finset.Ico M n, f u := by
      rw [← hint_eval n hn]
      exact (hanti.mono fun x (hx : x ∈ Set.Icc (M : ℝ) (n : ℝ)) ↦ hx.1).integral_le_sum_Ico hn
    have htot : F n - F M ≤ ∑ u ∈ Finset.Icc 2 n, f u := by
      linarith [hsplit, hIcc_ge, hcmp]
    calc
      1 - F M / F n = (F n - F M) / F n := by field_simp [hFn.ne']
      _ ≤ (∑ u ∈ Finset.Icc 2 n, f u) / F n := div_le_div_of_nonneg_right htot hFn.le
  have hhi : ∀ n : ℕ, M ≤ n →
      (∑ u ∈ Finset.Icc 2 n, f u) / F n ≤ 1 + (C + f M - F M) / F n := fun n hn ↦ by
    have hFn : 0 < F n := by
      have hn2 : 2 ≤ n := hM2.trans hn
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      dsimp only [F]
      positivity
    have hsplit : ∑ u ∈ Finset.Icc 2 n, f u =
        C + ∑ u ∈ Finset.Icc M n, f u := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
      exact (Finset.sum_Ico_consecutive (fun u : ℕ ↦ f u) hM2 (hn.trans (Nat.le_succ n))).symm
    have hsplit_M : ∑ u ∈ Finset.Icc M n, f u = f M + ∑ u ∈ Finset.Ico M n, f (u + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : M < n + 1)]
      congr 1
      have hs := (Finset.sum_Ico_add' (fun u : ℕ ↦ f u) M n 1).symm
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    have hcmp : ∑ u ∈ Finset.Ico M n, f (u + 1) ≤ F n - F M := by
      rw [← hint_eval n hn]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hanti.mono fun x (hx : x ∈ Set.Icc (M : ℝ) (n : ℝ)) ↦ hx.1).sum_le_integral_Ico hn
    have htot : ∑ u ∈ Finset.Icc 2 n, f u ≤ F n + (C + f M - F M) := by
      linarith [hsplit, hsplit_M, hcmp]
    calc
      (∑ u ∈ Finset.Icc 2 n, f u) / F n
        ≤ (F n + (C + f M - F M)) / F n := div_le_div_of_nonneg_right htot hFn.le
      _ = 1 + (C + f M - F M) / F n := by field_simp [hFn.ne']
  have htlo : Tendsto (fun n : ℕ ↦ 1 - F M / F n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hF_tendsto)
  have hthi : Tendsto (fun n : ℕ ↦ 1 + (C + f M - F M) / F n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hF_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo hthi
    (eventually_atTop.mpr ⟨M, hlo⟩) (eventually_atTop.mpr ⟨M, hhi⟩)

private lemma tendsto_mul_paretoProb_uniform_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n) /
        ((Real.log n) ^ (k - 1) / ((k - 1).factorial : ℝ)))
      atTop (𝓝 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    rw [paretoProb_uniform_one_left (by omega : 1 ≤ n)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  | succ k hk ih =>
    let b : ℕ → ℝ := fun u ↦
      (Real.log u) ^ (k - 1) / ((u : ℝ) * ((k - 1).factorial : ℝ))
    let B : ℕ → ℝ := fun n ↦ ∑ u ∈ Finset.Icc 2 n, b u
    let L : ℕ → ℝ := fun n ↦ (Real.log n) ^ k / (k.factorial : ℝ)
    have hL_eq : ∀ n : ℕ,
        L n = ((Real.log n) ^ ((k - 1) + 1) / (((k - 1) + 1 : ℕ) : ℝ)) /
          ((k - 1).factorial : ℝ) := fun n ↦ by
      have hfac : k.factorial = k * (k - 1).factorial :=
        (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      dsimp only [L]
      rw [hk1, hfac]
      push_cast
      ring
    have hB_div_L : Tendsto (fun n : ℕ ↦ B n / L n) atTop (𝓝 1) := by
      have hsum_eq : ∀ n : ℕ,
          B n / L n =
            (∑ u ∈ Finset.Icc 2 n, (Real.log u) ^ (k - 1) / (u : ℝ)) /
              ((Real.log n) ^ ((k - 1) + 1) / (((k - 1) + 1 : ℕ) : ℝ)) := fun n ↦ by
        have hfac_pos : ((k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hB_eq : B n =
            (∑ u ∈ Finset.Icc 2 n, (Real.log u) ^ (k - 1) / (u : ℝ)) /
              ((k - 1).factorial : ℝ) := by
          dsimp only [B, b]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hB_eq, hL_eq n, div_div_div_cancel_right₀ hfac_pos]
      simpa only [hsum_eq] using tendsto_sum_log_pow_div_nat (k - 1)
    have hL_atTop : Tendsto L atTop atTop := by
      have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun n : ℕ ↦ (Real.log n) ^ k) atTop atTop :=
        (tendsto_pow_atTop (by omega : k ≠ 0)).comp hlog
      exact hpow.atTop_div_const (Nat.cast_pos.mpr (Nat.factorial_pos k))
    let r : ℕ → ℝ := fun u ↦
      ((u : ℝ) * paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) /
        ((Real.log u) ^ (k - 1) / ((k - 1).factorial : ℝ))
    have hr_mul : ∀ u : ℕ, 2 ≤ u →
        paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u = r u * b u := fun u hu ↦ by
      have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog0 : Real.log u ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < u))).ne'
      have hfac0 : ((k - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [r, b]
      field_simp [hu0, hlog0, hfac0]
    have hb_nonneg : ∀ u : ℕ, 2 ≤ u → 0 ≤ b u := fun u hu ↦ by
      have hlog : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u))
      dsimp only [b]
      positivity
    have hmain : Tendsto
        (fun n : ℕ ↦
          (∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) / L n)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp ih (ε / 2) hε2
      let M : ℕ := max 2 U₀
      have hM2 : 2 ≤ M := le_max_left 2 U₀
      have hMU₀ : U₀ ≤ M := le_max_right 2 U₀
      let C₀ : ℝ := ∑ u ∈ Finset.Ico 1 M, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u
      let B₀ : ℝ := ∑ u ∈ Finset.Ico 2 M, b u
      have htlo : Tendsto
          (fun n : ℕ ↦ (1 - ε / 2) * (B n / L n) + (C₀ - (1 - ε / 2) * B₀) / L n)
          atTop (𝓝 (1 - ε / 2)) := by
        simpa only [mul_one, add_zero] using
          (hB_div_L.const_mul (1 - ε / 2)).add (tendsto_const_nhds.div_atTop hL_atTop)
      have hthi : Tendsto
          (fun n : ℕ ↦ (1 + ε / 2) * (B n / L n) + (C₀ - (1 + ε / 2) * B₀) / L n)
          atTop (𝓝 (1 + ε / 2)) := by
        simpa only [mul_one, add_zero] using
          (hB_div_L.const_mul (1 + ε / 2)).add (tendsto_const_nhds.div_atTop hL_atTop)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (htlo.eventually (eventually_gt_nhds (by linarith : 1 - ε < 1 - ε / 2)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (hthi.eventually (eventually_lt_nhds (by linarith : 1 + ε / 2 < 1 + ε)))
      refine ⟨max M (max N₁ N₂), fun n hn ↦ ?_⟩
      have hnM : M ≤ n := (le_max_left M _).trans hn
      have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right M _).trans hn)
      have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right M _).trans hn)
      have hn2 : 2 ≤ n := hM2.trans hnM
      have hLn_pos : 0 < L n := by
        have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        dsimp only [L]
        positivity
      have hsplit_p :
          ∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u =
            C₀ + ∑ u ∈ Finset.Icc M n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u := by
        rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
        exact (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M) (hnM.trans (Nat.le_succ n))).symm
      have hsplit_B : B n = B₀ + ∑ u ∈ Finset.Icc M n, b u := by
        dsimp only [B, B₀]
        rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
        exact (Finset.sum_Ico_consecutive _ hM2 (hnM.trans (Nat.le_succ n))).symm
      have hsum_lo : (1 - ε / 2) * (B n - B₀) ≤
          ∑ u ∈ Finset.Icc M n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u := by
        rw [show B n - B₀ = ∑ u ∈ Finset.Icc M n, b u from by linarith [hsplit_B],
          Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huM : M ≤ u := (Finset.mem_Icc.mp hu).1
        have hu2 : 2 ≤ u := hM2.trans huM
        have hr_dist := hU₀ u (hMU₀.trans huM)
        rw [Real.dist_eq, abs_lt] at hr_dist
        rw [hr_mul u hu2]
        exact mul_le_mul_of_nonneg_right (by dsimp only [r]; linarith [hr_dist.1]) (hb_nonneg u hu2)
      have hsum_hi :
          ∑ u ∈ Finset.Icc M n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u ≤
            (1 + ε / 2) * (B n - B₀) := by
        rw [show B n - B₀ = ∑ u ∈ Finset.Icc M n, b u from by linarith [hsplit_B],
          Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huM : M ≤ u := (Finset.mem_Icc.mp hu).1
        have hu2 : 2 ≤ u := hM2.trans huM
        have hr_dist := hU₀ u (hMU₀.trans huM)
        rw [Real.dist_eq, abs_lt] at hr_dist
        rw [hr_mul u hu2]
        exact mul_le_mul_of_nonneg_right (by dsimp only [r]; linarith [hr_dist.2]) (hb_nonneg u hu2)
      have hq_lo :
          (1 - ε / 2) * (B n / L n) + (C₀ - (1 - ε / 2) * B₀) / L n ≤
            (∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) /
              L n := by
        have htot : (1 - ε / 2) * B n + (C₀ - (1 - ε / 2) * B₀) ≤
            ∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u := by
          linarith [hsplit_p, hsum_lo]
        calc
          (1 - ε / 2) * (B n / L n) + (C₀ - (1 - ε / 2) * B₀) / L n
            = ((1 - ε / 2) * B n + (C₀ - (1 - ε / 2) * B₀)) / L n := by
              field_simp [hLn_pos.ne']
          _ ≤ (∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) /
                L n :=
              div_le_div_of_nonneg_right htot hLn_pos.le
      have hq_hi :
          (∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) / L n ≤
            (1 + ε / 2) * (B n / L n) + (C₀ - (1 + ε / 2) * B₀) / L n := by
        have htot :
            ∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u ≤
              (1 + ε / 2) * B n + (C₀ - (1 + ε / 2) * B₀) := by
          linarith [hsplit_p, hsum_hi]
        calc
          (∑ u ∈ Finset.Icc 1 n, paretoProb (TauCeti.Probability.uniformMeasure 0 1) k u) / L n
            ≤ ((1 + ε / 2) * B n + (C₀ - (1 + ε / 2) * B₀)) / L n :=
              div_le_div_of_nonneg_right htot hLn_pos.le
          _ = (1 + ε / 2) * (B n / L n) + (C₀ - (1 + ε / 2) * B₀) / L n := by
              field_simp [hLn_pos.ne']
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hN₁ n hnN₁, hN₂ n hnN₂]
    refine hmain.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [paretoProb_uniform_recurrence k hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [L, Nat.add_sub_cancel, mul_inv_cancel_left₀ hn0]

/-- **Fixed-dimension asymptotics (uniform case)**: for every fixed `1 ≤ k`,
`paretoProb (uniformMeasure 0 1) k n / ((log n) ^ (k - 1) / (n * (k - 1)!)) → 1` as `n → ∞`. -/
theorem tendsto_paretoProb_uniform_div_log_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n /
        ((Real.log n) ^ (k - 1) / ((n : ℝ) * ((k - 1).factorial : ℝ))))
      atTop (𝓝 1) := by
  refine (tendsto_mul_paretoProb_uniform_div hk).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- **Fixed-dimension asymptotics (general atomless case)**: for every atomless real probability
measure `μ` (`NullSingletonClass μ`) and every fixed `1 ≤ k`,
`paretoProb μ k n / ((log n) ^ (k - 1) / (n * (k - 1)!)) → 1` as `n → ∞`. -/
theorem tendsto_paretoProb_div_log_pow_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ paretoProb μ k n /
        ((Real.log n) ^ (k - 1) / ((n : ℝ) * ((k - 1).factorial : ℝ))))
      atTop (𝓝 1) := by
  refine (tendsto_paretoProb_uniform_div_log_pow hk).congr fun n ↦ ?_
  rw [paretoProb_eq_uniform_of_nullSingletonClass μ k n]

end FixedDimensionAsymptotics

end Papers.arxiv_2112_15534
