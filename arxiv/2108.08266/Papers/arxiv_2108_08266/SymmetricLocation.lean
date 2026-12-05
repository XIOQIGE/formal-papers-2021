module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Slavkovic, Roberto Molinari,
   "Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential
   Privacy", arXiv:2108.08266 (v1), https://arxiv.org/abs/2108.08266. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08266.Consistency
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Compactness.Compact

/-!
# Symmetric-Score Counterexample and Repaired Small-`k_n` Consistency

Formalizes the analysis of Corollary 1 and Appendix A.2
of Slavkovic and Molinari, *Perturbed M-Estimation: A Further Investigation of Robust Statistics
for Differential Privacy* (`arXiv:2108.08266v1`):

1. A concrete, bounded, symmetric-score, i.i.d. model (`ceScore`, `ceDataMeasure`) satisfying
   (A1)–(A3) on `CEParam = [0, 1]` where the RobHyt M-estimator with `k_n = (n + 1)^{-1/4}` stays
   bounded away from the unique `L_2` minimizer `θ₀ = 1/4` with probability tending to `1`,
   refuting Corollary 1 as stated.
2. The uniform sandwich bound `|(1 / k) * robhytEmpiricalRisk k s d θ - l1EmpiricalRisk s d θ| ≤
   (k / 2) * log 2` and the sharp repaired consistency theorem for `k_n → 0⁺` under unique `L_1`
   score risk minimization (`corol_sym_repaired_of_tendsto_zero_l1_identifiable`).
3. Sharp consistency theorems for symmetric location models (`s(θ; y) = y - θ`) both for
   `k_n → 0⁺` (`tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`, instantiated on
   Gaussian noise in `gaussianLocation_consistency_witness`) and for `k_n → ∞`
   (`tendsto_robhytEstimator_symmetricLocation_of_atTop`), plus strict population RobHyt
   uniqueness for every `k > 0` (`populationRobhytRisk_symmetricLocation_lt`).

## Main declarations

* `Papers.arxiv_2108_08266.CEParam`, `Papers.arxiv_2108_08266.ceTheta0`,
  `Papers.arxiv_2108_08266.ceScore`, `Papers.arxiv_2108_08266.ceDataPMF`,
  `Papers.arxiv_2108_08266.ceDataMeasure`, `Papers.arxiv_2108_08266.ceRateSeq`,
  `Papers.arxiv_2108_08266.corol_sym_counterexample`: counterexample to Corollary 1 as stated.
* `Papers.arxiv_2108_08266.l1EmpiricalRisk`,
  `Papers.arxiv_2108_08266.abs_robhytEmpiricalRisk_div_sub_l1EmpiricalRisk_le`,
  `Papers.arxiv_2108_08266.corol_sym_repaired_of_tendsto_zero_l1_identifiable`: repaired
  small-`k_n` consistency under `L_1` identifiability.
* `Papers.arxiv_2108_08266.tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`,
  `Papers.arxiv_2108_08266.populationRobhytRisk_symmetricLocation_lt`,
  `Papers.arxiv_2108_08266.tendsto_robhytEstimator_symmetricLocation_of_atTop`,
  `Papers.arxiv_2108_08266.gaussianLocation_consistency_witness`: symmetric location
  consistency and Gaussian witness.

## Source correspondence

From `main.tex` (`arXiv:2108.08266v1`):

- `\label{corol_sym}`, `\label{app.cor}` (lines 324–328, 699–713):
  `corol_sym_counterexample`, `corol_sym_repaired_of_tendsto_zero_l1_identifiable`,
  `tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`,
  `tendsto_robhytEstimator_symmetricLocation_of_atTop`,
  `gaussianLocation_consistency_witness`.

## Formalization Notes

In Appendix A.2 (`\label{app.cor}`, lines 702–711), the proof of `\label{corol_sym}` drops the
absolute value from `|s_i(θ)|^3 / k` in `\label{app.prop}` (line 691) and claims that
distributional symmetry of `s(θ; d_i)` makes the `L_2`-vs-RobHyt discrepancy `O_p(1 / (k_n √n))`
so that `θ̂ →^P θ₀` whenever `k_n ≥ x_n` with `x_n → 0` and `√n x_n → ∞`. As `k_n → 0`, the
rescaled objective `ρ_{k_n}(z) / k_n` converges uniformly to `|z|` rather than `z^2`, so `θ̂`
tracks minimizers of `E[|s(θ; d)|]` rather than `E[s(θ; d)^2]`. `corol_sym_counterexample` gives a
bounded, symmetric, i.i.d. model satisfying (A1)–(A3) where `θ̂` fails to converge to `θ₀` for
`k_n = (n + 1)^{-1/4}`, while `corol_sym_repaired_of_tendsto_zero_l1_identifiable` and
`tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero` prove the sharp repaired small-`k_n`
consistency theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_08266

/-! ### 1. Counterexample to Corollary 1 (`k_n → 0`) -/

/-- Parameter domain `Θ = [0, 1]` for the Corollary 1 counterexample. -/
abbrev CEParam : Type := Set.Icc (0 : ℝ) 1

/-- True population `L_2` minimizer `θ₀ = 1/4` in `CEParam`. -/
noncomputable def ceTheta0 : CEParam := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Unfolding lemma for `ceTheta0`. -/
theorem ceTheta0_val : (ceTheta0 : ℝ) = 1 / 4 := by rfl

/-- Bounded symmetric-score model `s(θ; (u, sgn)) = ±((1 - θ) if u else θ)` on `Bool × Bool`. -/
def ceScore (θ : CEParam) (d : Bool × Bool) : ℝ :=
  (if d.2 then (1 : ℝ) else -1) * (if d.1 then 1 - (θ : ℝ) else (θ : ℝ))

/-- Unfolding lemma for `ceScore`. -/
theorem ceScore_def (θ : CEParam) (d : Bool × Bool) :
    ceScore θ d = (if d.2 then (1 : ℝ) else -1) * (if d.1 then 1 - (θ : ℝ) else (θ : ℝ)) := by
  rfl

/-- Evaluation lemma for `ceScore`. -/
@[simp]
theorem ceScore_apply (θ : CEParam) (d : Bool × Bool) :
    ceScore θ d = (if d.2 then (1 : ℝ) else -1) * (if d.1 then 1 - (θ : ℝ) else (θ : ℝ)) := by
  rfl

/-- Probability mass function on `Bool × Bool` with `P(u = true) = 1/4` and independent fair sign
`P(sgn = true) = 1/2`. -/
noncomputable def ceDataPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun d : Bool × Bool ↦ if d.1 then (1 / 8 : ℝ≥0∞) else (3 / 8 : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, div_eq_mul_inv]
    calc
      (1 * (8 : ℝ≥0∞)⁻¹ + 1 * 8⁻¹) + (3 * 8⁻¹ + 3 * 8⁻¹)
          = 8 * (8 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Unfolding lemma for `ceDataPMF`. -/
theorem ceDataPMF_def (d : Bool × Bool) :
    ceDataPMF d = if d.1 then (1 / 8 : ℝ≥0∞) else (3 / 8 : ℝ≥0∞) := by
  rw [ceDataPMF, PMF.ofFintype_apply]

/-- Probability measure on `Bool × Bool` induced by `ceDataPMF`. -/
noncomputable def ceDataMeasure : Measure (Bool × Bool) := ceDataPMF.toMeasure

/-- Unfolding lemma for `ceDataMeasure`. -/
theorem ceDataMeasure_def : ceDataMeasure = ceDataPMF.toMeasure := by rfl

instance instIsProbabilityMeasureCeDataMeasure : IsProbabilityMeasure ceDataMeasure := by
  rw [ceDataMeasure_def]
  infer_instance

/-- Slowly decaying tuning sequence `x_n = (√(√(n + 1)))⁻¹`, satisfying `x_n → 0` and
`√(n + 1) * x_n → ∞`. -/
noncomputable def ceRateSeq (n : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹

/-- Unfolding lemma for `ceRateSeq`. -/
theorem ceRateSeq_def (n : ℕ) : ceRateSeq n = (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by rfl

private lemma integral_ceDataMeasure (f : Bool × Bool → ℝ) :
    (∫ x, f x ∂ceDataMeasure) =
      (3 / 8 : ℝ) * f (false, false) + (3 / 8 : ℝ) * f (false, true) +
        (1 / 8 : ℝ) * f (true, false) + (1 / 8 : ℝ) * f (true, true) := by
  rw [ceDataMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ceDataPMF_def, Bool.false_eq_true, ↓reduceIte, smul_eq_mul,
    ENNReal.toReal_div]
  norm_num; ring

private lemma ceScore_neg_distrib (θ : CEParam) :
    Measure.map (fun x ↦ -ceScore θ x) ceDataMeasure = Measure.map (ceScore θ) ceDataMeasure := by
  have heq : (fun x : Bool × Bool ↦ -ceScore θ x) =
      (ceScore θ) ∘ (fun x : Bool × Bool ↦ (x.1, !x.2)) := by
    ext ⟨u, sgn⟩; cases u <;> cases sgn <;> simp
  have hflip : ceDataPMF.map (fun x : Bool × Bool ↦ (x.1, !x.2)) = ceDataPMF := by
    ext ⟨u, sgn⟩
    rw [PMF.map_apply, tsum_eq_single (u, !sgn)]
    · simp only [ceDataPMF_def, Bool.not_not, ↓reduceIte]
    · intro ⟨u', sgn'⟩ hne
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      intro ⟨hu, hs⟩
      cases hu
      cases sgn <;> cases sgn' <;> simp at hs <;> exact False.elim (hne rfl)
  have hmp : Measure.map (fun x : Bool × Bool ↦ (x.1, !x.2)) ceDataMeasure = ceDataMeasure := by
    rw [ceDataMeasure_def, PMF.toMeasure_map (fun x : Bool × Bool ↦ (x.1, !x.2)) ceDataPMF
      (measurable_of_finite _), hflip]
  rw [heq, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hmp]

private lemma cePopulationL2Risk_eq (θ : CEParam) :
    populationL2Risk ceDataMeasure ceScore θ = ((θ : ℝ) - 1 / 4) ^ 2 + 3 / 16 := by
  rw [populationL2Risk_def, integral_ceDataMeasure]
  simp only [ceScore_def, Bool.false_eq_true, ↓reduceIte]; ring

private lemma ce_empirical_fraction_chebyshev (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ ceDataMeasure).real
        {ω : Fin (n + 1) → Bool × Bool |
          (3 / 8 : ℝ) < ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ∑ i : Fin (n + 1), if (ω i).1 then (1 : ℝ) else 0} ≤
      12 / ((n + 1 : ℕ) : ℝ) := by
  let P_n : Measure (Fin (n + 1) → Bool × Bool) := Measure.pi fun _ ↦ ceDataMeasure
  let ind : Bool × Bool → ℝ := fun d ↦ if d.1 then 1 else 0
  let p_hat : (Fin (n + 1) → Bool × Bool) → ℝ := fun ω ↦
    ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), ind (ω i)
  have hind_meas : Measurable ind := measurable_of_finite _
  have hE_ind : (∫ d, ind d ∂ceDataMeasure) = 1 / 4 := by
    rw [integral_ceDataMeasure]; norm_num [ind]
  have hE_ind_sq : (∫ d, (ind d) ^ 2 ∂ceDataMeasure) = 1 / 4 := by
    rw [integral_ceDataMeasure]; norm_num [ind]
  have hind_memLp : MemLp ind 2 ceDataMeasure :=
    (memLp_two_iff_integrable_sq hind_meas.aestronglyMeasurable).mpr Integrable.of_finite
  have hVar_ind : variance ind ceDataMeasure = 3 / 16 := by
    rw [variance_eq_sub hind_memLp]; simp only [Pi.pow_apply, hE_ind_sq, hE_ind]; norm_num
  have hterm_memLp (i : Fin (n + 1)) :
      MemLp (fun ω : Fin (n + 1) → Bool × Bool ↦ ind (ω i)) 2 P_n :=
    hind_memLp.comp_measurePreserving (measurePreserving_eval _ i)
  have hp_memLp : MemLp p_hat 2 P_n :=
    (memLp_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hterm_memLp i).const_mul _
  have hE_p : (∫ ω, p_hat ω ∂P_n) = 1 / 4 := by
    dsimp [p_hat]
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
        (hterm_memLp i).integrable one_le_two]
    have hterm (i : Fin (n + 1)) : (∫ ω, ind (ω i) ∂P_n) = 1 / 4 := by
      have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ ceDataMeasure) i
      calc
        (∫ ω, ind (ω i) ∂P_n)
            = ∫ y, ind y ∂(Measure.map (Function.eval i) (Measure.pi fun _ ↦ ceDataMeasure)) :=
              (integral_map (measurable_pi_apply i).aemeasurable
                hind_meas.aestronglyMeasurable).symm
        _ = ∫ y, ind y ∂ceDataMeasure := by rw [hmp.map_eq]
        _ = 1 / 4 := hE_ind
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    field_simp [hn_pos.ne']
  have hIndep : Pairwise fun i j : Fin (n + 1) ↦
      IndepFun (fun ω : Fin (n + 1) → Bool × Bool ↦ ind (ω i)) (fun ω ↦ ind (ω j)) P_n :=
    fun i j hij ↦ (iIndepFun_pi fun _ ↦ hind_meas.aemeasurable).indepFun hij
  have hVar_p : variance p_hat P_n = (3 / 16 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    dsimp [p_hat]; rw [variance_const_mul]
    have hsum_fn : (fun ω : Fin (n + 1) → Bool × Bool ↦ ∑ i : Fin (n + 1), ind (ω i)) =
        ∑ i : Fin (n + 1), fun ω ↦ ind (ω i) := by ext ω; simp
    rw [hsum_fn, IndepFun.variance_sum (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun i _ ↦ hterm_memLp i) (fun i _ j _ hij ↦ hIndep hij)]
    have hvi (i : Fin (n + 1)) :
        variance (fun ω : Fin (n + 1) → Bool × Bool ↦ ind (ω i)) P_n = 3 / 16 :=
      ((measurePreserving_eval (fun _ : Fin (n + 1) ↦ ceDataMeasure) i).variance_fun_comp
        hind_meas.aemeasurable).trans hVar_ind
    simp_rw [hvi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    field_simp [hn_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hp_memLp (by norm_num : (0 : ℝ) < 1 / 8)
  rw [hE_p, hVar_p] at hcheb
  have hmono : P_n.real {ω | (3 / 8 : ℝ) < p_hat ω} ≤
      P_n.real {ω | (1 / 8 : ℝ) ≤ |p_hat ω - 1 / 4|} :=
    measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (show (1 / 8 : ℝ) < p_hat ω - 1 / 4 by linarith).le.trans (le_abs_self _)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
  exact hmono.trans (hto.trans_eq (by ring))

/-- Concrete counterexample refuting Corollary 1 as literally stated:
for the compact domain `CEParam = [0, 1]`, bounded symmetric-distribution score `ceScore`, i.i.d.
draws from `ceDataMeasure`, unique `L_2` minimizer `ceTheta0 = 1/4`, and tuning rate
`k n = ceRateSeq n = (√(√(n + 1)))⁻¹` satisfying `k n → 0` and `√(n + 1) * k n → ∞`, every
RobHyt M-estimator stays bounded away from `ceTheta0` with probability tending to `1`. -/
theorem corol_sym_counterexample :
    CompactSpace CEParam ∧
      (∀ θ : CEParam, Measure.map (fun x ↦ -ceScore θ x) ceDataMeasure =
        Measure.map (ceScore θ) ceDataMeasure) ∧
      (∀ θ : CEParam, ∫ x, ceScore θ x ∂ceDataMeasure = 0) ∧
      (∀ θ : CEParam, ∀ x : Bool × Bool, |ceScore θ x| ≤ 1) ∧
      Continuous (populationL2Risk ceDataMeasure ceScore) ∧
      (∀ θ : CEParam, θ ≠ ceTheta0 →
        populationL2Risk ceDataMeasure ceScore ceTheta0 <
          populationL2Risk ceDataMeasure ceScore θ) ∧
      (∀ n : ℕ, 0 < ceRateSeq n) ∧
      Tendsto ceRateSeq atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) * ceRateSeq n) atTop atTop ∧
      (∀ θ_hat : (n : ℕ) → (Fin (n + 1) → Bool × Bool) → CEParam,
        (∀ n ω, IsRobhytEstimator Set.univ (ceRateSeq n) ceScore ω (θ_hat n ω)) →
        Tendsto (fun n : ℕ ↦
          (Measure.pi fun _ : Fin (n + 1) ↦ ceDataMeasure).real
            {ω | (1 / 8 : ℝ) ≤ dist (θ_hat n ω) ceTheta0}) atTop (𝓝 1) ∧
        ¬ Tendsto (fun n : ℕ ↦
          (Measure.pi fun _ : Fin (n + 1) ↦ ceDataMeasure).real
            {ω | (1 / 8 : ℝ) ≤ dist (θ_hat n ω) ceTheta0}) atTop (𝓝 0)) := by
  have hcomp : CompactSpace CEParam := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmean : ∀ θ : CEParam, ∫ x, ceScore θ x ∂ceDataMeasure = 0 := fun θ ↦ by
    rw [integral_ceDataMeasure]; simp only [ceScore_def, Bool.false_eq_true, ↓reduceIte]; ring
  have hbdd : ∀ θ : CEParam, ∀ x : Bool × Bool, |ceScore θ x| ≤ 1 := fun θ ⟨u, sgn⟩ ↦ by
    have h01 : (0 : ℝ) ≤ θ.1 ∧ θ.1 ≤ 1 := θ.2
    cases sgn <;> cases u <;> simp [abs_of_nonneg, abs_of_nonpos, h01.1, h01.2]
  have hL2_cont : Continuous (populationL2Risk ceDataMeasure ceScore) := by
    rw [show populationL2Risk ceDataMeasure ceScore =
      fun θ : CEParam ↦ ((θ : ℝ) - 1 / 4) ^ 2 + 3 / 16 from funext cePopulationL2Risk_eq]
    exact ((continuous_subtype_val.sub continuous_const).pow 2).add continuous_const
  have hL2_uniq : ∀ θ : CEParam, θ ≠ ceTheta0 →
      populationL2Risk ceDataMeasure ceScore ceTheta0 <
        populationL2Risk ceDataMeasure ceScore θ := by
    intro θ hne
    rw [cePopulationL2Risk_eq, cePopulationL2Risk_eq, ceTheta0_val]
    have hpos : 0 < ((θ : ℝ) - 1 / 4) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))
    norm_num; linarith
  have hk_pos : ∀ n : ℕ, 0 < ceRateSeq n := fun n ↦ by rw [ceRateSeq_def]; positivity
  have hroot4 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt ((n : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp <| Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hk_zero : Tendsto ceRateSeq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hroot4
  have hk_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) * ceRateSeq n) atTop atTop := by
    refine hroot4.congr fun n ↦ ?_
    rw [ceRateSeq_def]
    have hnn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have hpos : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by positivity
    calc
      Real.sqrt (Real.sqrt ((n : ℝ) + 1))
          = (Real.sqrt (Real.sqrt ((n : ℝ) + 1)) * Real.sqrt (Real.sqrt ((n : ℝ) + 1))) *
              (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by field_simp [hpos.ne']
      _ = Real.sqrt ((n : ℝ) + 1) * (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by
          rw [Real.mul_self_sqrt hnn]
  refine ⟨hcomp, ceScore_neg_distrib, hmean, hbdd, hL2_cont, hL2_uniq, hk_pos, hk_zero, hk_sqrt, ?_⟩
  intro θ_hat hest
  let P_n : (n : ℕ) → Measure (Fin (n + 1) → Bool × Bool) :=
    fun _ ↦ Measure.pi fun _ ↦ ceDataMeasure
  let p_hat : (n : ℕ) → (Fin (n + 1) → Bool × Bool) → ℝ := fun n ω ↦
    ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), if (ω i).1 then (1 : ℝ) else 0
  let θ_zero : CEParam := ⟨0, by norm_num, by norm_num⟩
  have htend_one : Tendsto (fun n : ℕ ↦
      (P_n n).real {ω | (1 / 8 : ℝ) ≤ dist (θ_hat n ω) ceTheta0}) atTop (𝓝 1) := by
    have hlower : Tendsto (fun n : ℕ ↦ 1 - 12 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (12 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero, Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards
      [hk_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * Real.log 2)))]
      with n hkn
    have hsub : {ω : Fin (n + 1) → Bool × Bool | p_hat n ω ≤ 3 / 8} ⊆
        {ω | (1 / 8 : ℝ) ≤ dist (θ_hat n ω) ceTheta0} := by
      intro ω hω
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hval_ge : (1 / 8 : ℝ) < (θ_hat n ω : ℝ) := by
        have hdist : |(θ_hat n ω : ℝ) - 1 / 4| < 1 / 8 := by
          simpa [Subtype.dist_eq, Real.dist_eq, ceTheta0_val] using hlt
        linarith [(abs_lt.mp hdist).1]
      have hval_le : (θ_hat n ω : ℝ) ≤ 1 := (θ_hat n ω).2.2
      let k : ℝ := ceRateSeq n
      have hk : 0 < k := hk_pos n
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hopt : robhytEmpiricalRisk k ceScore ω (θ_hat n ω) ≤
          robhytEmpiricalRisk k ceScore ω θ_zero :=
        ((isRobhytEstimator_def Set.univ k ceScore ω (θ_hat n ω)).mp (hest n ω)).2
          θ_zero (Set.mem_univ θ_zero)
      have hR0 : robhytEmpiricalRisk k ceScore ω θ_zero ≤ k * p_hat n ω := by
        rw [robhytEmpiricalRisk_def]
        have hsum : ∑ i : Fin (n + 1), robhytLoss k (ceScore θ_zero (ω i)) ≤
            k * ∑ i : Fin (n + 1), if (ω i).1 then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle := robhytLoss_le_linear hk (ceScore θ_zero (ω i))
          have habs : |ceScore θ_zero (ω i)| = if (ω i).1 then (1 : ℝ) else 0 := by
            cases h1 : (ω i).1 <;> cases h2 : (ω i).2 <;> simp [θ_zero, h1, h2]
          rwa [habs] at hle
        nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity,
          show (1 / ((n + 1 : ℕ) : ℝ)) *
            (k * ∑ i : Fin (n + 1), if (ω i).1 then (1 : ℝ) else 0) = k * p_hat n ω by
              dsimp [p_hat]; ring]
      have hRθ : k * ((1 - p_hat n ω) * (θ_hat n ω : ℝ) + p_hat n ω * (1 - (θ_hat n ω : ℝ))) -
          (k ^ 2 / 2) * Real.log 2 ≤ robhytEmpiricalRisk k ceScore ω (θ_hat n ω) := by
        rw [robhytEmpiricalRisk_def]
        have hsum : ∑ i : Fin (n + 1),
            (k * |ceScore (θ_hat n ω) (ω i)| - (k ^ 2 / 2) * Real.log 2) ≤
            ∑ i : Fin (n + 1), robhytLoss k (ceScore (θ_hat n ω) (ω i)) :=
          Finset.sum_le_sum fun i _ ↦ linear_sub_log_le_robhytLoss hk _
        have habs_sum : ∑ i : Fin (n + 1),
            (k * |ceScore (θ_hat n ω) (ω i)| - (k ^ 2 / 2) * Real.log 2) =
            ((n + 1 : ℕ) : ℝ) * (k * ((1 - p_hat n ω) * (θ_hat n ω : ℝ) +
              p_hat n ω * (1 - (θ_hat n ω : ℝ))) - (k ^ 2 / 2) * Real.log 2) := by
          have hi (i : Fin (n + 1)) : |ceScore (θ_hat n ω) (ω i)| =
              (1 - if (ω i).1 then (1 : ℝ) else 0) * (θ_hat n ω : ℝ) +
                (if (ω i).1 then (1 : ℝ) else 0) * (1 - (θ_hat n ω : ℝ)) := by
            have hnn1 : 0 ≤ (θ_hat n ω : ℝ) := (θ_hat n ω).2.1
            have hnn2 : 0 ≤ 1 - (θ_hat n ω : ℝ) := sub_nonneg.mpr hval_le
            have hnp : (θ_hat n ω : ℝ) - 1 ≤ 0 := sub_nonpos.mpr hval_le
            cases h1 : (ω i).1 <;> cases h2 : (ω i).2 <;>
              simp [h1, h2, abs_of_nonneg, abs_of_nonpos, hnn1, hnn2, hnp]
          simp_rw [hi, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp [p_hat]; field_simp [hn_pos.ne']
        rw [habs_sum] at hsum
        have hmul :=
          mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        have heq : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) *
            (k * ((1 - p_hat n ω) * (θ_hat n ω : ℝ) +
              p_hat n ω * (1 - (θ_hat n ω : ℝ))) - (k ^ 2 / 2) * Real.log 2)) =
            k * ((1 - p_hat n ω) * (θ_hat n ω : ℝ) +
              p_hat n ω * (1 - (θ_hat n ω : ℝ))) - (k ^ 2 / 2) * Real.log 2 := by
          field_simp [hn_pos.ne']
        linarith
      have hgap : (1 / 32 : ℝ) ≤ (1 - 2 * p_hat n ω) * (θ_hat n ω : ℝ) := by
        have h1 : (1 / 4 : ℝ) ≤ 1 - 2 * p_hat n ω := by linarith [show p_hat n ω ≤ 3 / 8 from hω]
        nlinarith
      have hlog : (k / 2) * Real.log 2 < 1 / 32 := by
        have hkn' : k < 1 / (16 * Real.log 2) := by simpa [k] using hkn
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc
          (k / 2) * Real.log 2 < ((1 / (16 * Real.log 2)) / 2) * Real.log 2 :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hkn' zero_lt_two) hl2
          _ = 1 / 32 := by field_simp [hl2.ne']; norm_num
      have hdiff_pos : 0 < k * ((1 - 2 * p_hat n ω) * (θ_hat n ω : ℝ) - (k / 2) * Real.log 2) :=
        mul_pos hk (by linarith)
      have hcomb : k * ((1 - p_hat n ω) * (θ_hat n ω : ℝ) + p_hat n ω * (1 - (θ_hat n ω : ℝ))) -
          (k ^ 2 / 2) * Real.log 2 - k * p_hat n ω =
          k * ((1 - 2 * p_hat n ω) * (θ_hat n ω : ℝ) - (k / 2) * Real.log 2) := by ring
      linarith
    have hcomp_meas : MeasurableSet {ω : Fin (n + 1) → Bool × Bool | (3 / 8 : ℝ) < p_hat n ω} :=
      measurableSet_lt measurable_const (measurable_of_finite _)
    have hcompl : {ω : Fin (n + 1) → Bool × Bool | (3 / 8 : ℝ) < p_hat n ω}ᶜ =
        {ω | p_hat n ω ≤ 3 / 8} := by ext ω; simp [not_lt]
    have hprob_ge : 1 - 12 / ((n + 1 : ℕ) : ℝ) ≤ (P_n n).real {ω | p_hat n ω ≤ 3 / 8} := by
      rw [← hcompl, probReal_compl_eq_one_sub hcomp_meas]
      linarith [ce_empirical_fraction_chebyshev n]
    exact hprob_ge.trans (measureReal_mono hsub)
  exact ⟨htend_one, fun htend_zero ↦ one_ne_zero (tendsto_nhds_unique htend_one htend_zero)⟩

/-! ### 2. Repaired Small-`k_n` Consistency Under `L_1` Identifiability -/

/-- The empirical `L_1` score risk `(1 / n) ∑_{i=1}^n |s(θ; d_i)|`. -/
noncomputable def l1EmpiricalRisk {n : ℕ} {Θ 𝒟 : Type*}
    (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) : ℝ :=
  empiricalRisk (fun θ' x ↦ |s θ' x|) d θ

/-- Unfolding lemma for `l1EmpiricalRisk`. -/
theorem l1EmpiricalRisk_def {n : ℕ} {Θ 𝒟 : Type*} (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    l1EmpiricalRisk s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| := by
  exact empiricalRisk_def (fun θ' x ↦ |s θ' x|) d θ

/-- Evaluation lemma for `l1EmpiricalRisk`. -/
@[simp]
theorem l1EmpiricalRisk_apply {n : ℕ} {Θ 𝒟 : Type*} (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    l1EmpiricalRisk s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| := by
  exact empiricalRisk_def (fun θ' x ↦ |s θ' x|) d θ

/-- Deterministic uniform sandwich bound for the rescaled empirical RobHyt risk as `k → 0⁺`:
`|(1 / k) * robhytEmpiricalRisk k s d θ - l1EmpiricalRisk s d θ| ≤ (k / 2) * log 2` for every
`k > 0`, `θ`, and `d`. -/
theorem abs_robhytEmpiricalRisk_div_sub_l1EmpiricalRisk_le {n : ℕ} {Θ 𝒟 : Type*}
    {k : ℝ} (hk : 0 < k) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    |(1 / k) * robhytEmpiricalRisk k s d θ - l1EmpiricalRisk s d θ| ≤ (k / 2) * Real.log 2 := by
  by_cases hn : n = 0
  · subst hn
    simp only [robhytEmpiricalRisk_apply, l1EmpiricalRisk_apply, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, sub_self, abs_zero]
    exact mul_nonneg (half_pos hk).le (Real.log_nonneg (by norm_num))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hupper : (1 / k) * robhytEmpiricalRisk k s d θ ≤ l1EmpiricalRisk s d θ := by
      rw [robhytEmpiricalRisk_def, l1EmpiricalRisk_def]
      have hsum : ∑ i : Fin n, robhytLoss k (s θ (d i)) ≤ k * ∑ i : Fin n, |s θ (d i)| := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ robhytLoss_le_linear hk _
      calc
        (1 / k) * ((1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss k (s θ (d i)))
            ≤ (1 / k) * ((1 / (n : ℝ)) * (k * ∑ i : Fin n, |s θ (d i)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
        _ = (1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| := by field_simp [hk.ne']
    have hlower : l1EmpiricalRisk s d θ - (k / 2) * Real.log 2 ≤
        (1 / k) * robhytEmpiricalRisk k s d θ := by
      rw [robhytEmpiricalRisk_def, l1EmpiricalRisk_def]
      have hsum : ∑ i : Fin n, (k * |s θ (d i)| - (k ^ 2 / 2) * Real.log 2) ≤
          ∑ i : Fin n, robhytLoss k (s θ (d i)) :=
        Finset.sum_le_sum fun i _ ↦ linear_sub_log_le_robhytLoss hk _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / k) * (1 / (n : ℝ)))
      have heq1 : (1 / k) * (1 / (n : ℝ)) *
          (k * ∑ i : Fin n, |s θ (d i)| - (n : ℝ) * ((k ^ 2 / 2) * Real.log 2)) =
          (1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| - (k / 2) * Real.log 2 := by
        field_simp [hk.ne', hn_pos.ne']
      have heq2 : (1 / k) * (1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss k (s θ (d i)) =
          (1 / k) * ((1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss k (s θ (d i))) := by ring
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp repaired small-`k_n` consistency theorem: when `k_n > 0` and `k_n → 0` (including
rates with `√n * k_n → ∞`), the RobHyt M-estimator minimizes `(1 / k_n) * robhytEmpiricalRisk`,
which converges uniformly in probability to `populationL1Risk μ s`. Thus, on a compact metric
space `Θ` with continuous `populationL1Risk μ s` uniquely minimized at `θ₀` and i.i.d. data
having `L_2` score envelope and `L_1` Lipschitz modulus, `θ_hat n →^P θ₀`. -/
theorem corol_sym_repaired_of_tendsto_zero_l1_identifiable {Θ 𝒟 Ω : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure 𝒟} [IsFiniteMeasure μ] {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {s : Θ → 𝒟 → ℝ} (hs_meas : ∀ θ, Measurable (s θ))
    {M_env L_env : 𝒟 → ℝ}
    (hM_meas : Measurable M_env) (hM_nn : ∀ x, 0 ≤ M_env x)
    (hM_bound : ∀ θ x, |s θ x| ≤ M_env x) (hM2 : Integrable (fun x ↦ (M_env x) ^ 2) μ)
    (hL_meas : Measurable L_env) (hL_nn : ∀ x, 0 ≤ L_env x)
    (hL_lip : ∀ θ θ' x, |s θ x - s θ' x| ≤ L_env x * dist θ θ')
    (hL1 : Integrable L_env μ)
    {θ₀ : Θ} (hcont : Continuous (populationL1Risk μ s))
    (huniq : ∀ θ : Θ, θ ≠ θ₀ → populationL1Risk μ s θ₀ < populationL1Risk μ s θ)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_zero : Tendsto k atTop (𝓝 0))
    {θ_hat : ℕ → Ω → Θ}
    (hest : ∀ n ω, IsRobhytEstimator Set.univ (k n) s (fun i : Fin (n + 1) ↦ X i ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) := by
  have hM1 : Integrable M_env μ :=
    integrable_of_integrable_pow_two hM_meas.aestronglyMeasurable hM_nn hM2
  have h1 (θ : Θ) : Integrable (fun x ↦ |s θ x|) μ :=
    hM1.mono' (continuous_abs.measurable.comp (hs_meas θ)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hM_bound θ x)
  have h2 (θ : Θ) : Integrable (fun x ↦ (|s θ x|) ^ 2) μ :=
    hM2.mono' ((continuous_abs.measurable.comp (hs_meas θ)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_bound θ x) 2)
  have hL1_conv : HasUniformCriterionConvergence (fun _ : ℕ ↦ P) Set.univ
      (fun n ω θ ↦ l1EmpiricalRisk s (fun i : Fin (n + 1) ↦ X i ω) θ)
      (populationL1Risk μ s) := by
    have hconv := uniform_empiricalMean_convergence_of_iid hX_meas hX_law hX_indep
      (fun θ ↦ continuous_abs.measurable.comp (hs_meas θ)) h1 h2 hL_meas hL_nn
      (fun θ θ' x ↦ (abs_abs_sub_abs_le_abs_sub (s θ x) (s θ' x)).trans (hL_lip θ θ' x)) hL1
    convert hconv using 1 <;> ext <;> simp [l1EmpiricalRisk_apply, populationL1Risk_apply]
  rw [hasUniformCriterionConvergence_iff] at hL1_conv
  obtain ⟨U₁, hU₁_meas, hU₁_bound, hU₁_tend⟩ := hL1_conv
  have hrescaled_conv : HasUniformCriterionConvergence (fun _ : ℕ ↦ P) Set.univ
      (fun n ω θ ↦ (1 / k n) * robhytEmpiricalRisk (k n) s (fun i : Fin (n + 1) ↦ X i ω) θ)
      (populationL1Risk μ s) := by
    rw [hasUniformCriterionConvergence_iff]
    refine ⟨fun n ω ↦ (k n / 2) * Real.log 2 + U₁ n ω,
      fun n ↦ measurable_const.add (hU₁_meas n), fun n ω θ hθ ↦ ?_, fun c hc ↦ ?_⟩
    · exact (abs_sub_le _ (l1EmpiricalRisk s (fun i : Fin (n + 1) ↦ X i ω) θ) _).trans
        (add_le_add (abs_robhytEmpiricalRisk_div_sub_l1EmpiricalRisk_le (hk_pos n) _ _ _)
          (hU₁_bound n ω θ hθ))
    · have hk_log : Tendsto (fun n : ℕ ↦ (k n / 2) * Real.log 2) atTop (𝓝 0) := by
        simpa only [zero_div, zero_mul] using (hk_zero.div_const 2).mul_const (Real.log 2)
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hk_log.eventually (gt_mem_nhds (half_pos hc)),
        (hU₁_tend (c / 2) (half_pos hc)).eventually (gt_mem_nhds hη)] with n hkn hnU
      have hkn' : (k n / 2) * Real.log 2 < c / 2 := by
        have hnn : 0 ≤ (k n / 2) * Real.log 2 :=
          mul_nonneg (half_pos (hk_pos n)).le (Real.log_nonneg (by norm_num))
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hkn
      have hsub : {ω : Ω | c ≤ (k n / 2) * Real.log 2 + U₁ n ω} ⊆ {ω | c / 2 ≤ U₁ n ω} :=
        fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      have hnU' : P.real {ω | c / 2 ≤ U₁ n ω} < η := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnU
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
        (measureReal_mono hsub).trans_lt hnU'
  exact tendsto_minimizer_of_hasUniformCriterionConvergence isCompact_univ (Set.mem_univ θ₀)
    hcont.continuousOn (fun θ _ hne ↦ huniq θ hne) hrescaled_conv
    (fun n ω ↦ ⟨Set.mem_univ _, fun θ _ ↦ mul_le_mul_of_nonneg_left
      (((isRobhytEstimator_def Set.univ (k n) s _ (θ_hat n ω)).mp (hest n ω)).2
        θ (Set.mem_univ θ)) (one_div_nonneg.mpr (hk_pos n).le)⟩) hε

/-! ### 3. Symmetric Location Consistency and Gaussian Witness -/

private lemma integral_sub_pos_of_symmetric_midpoint {μ : Measure ℝ}
    (hsym : Measure.map (fun e ↦ -e) μ = μ) {g : ℝ → ℝ} (hg_even : ∀ e, g (-e) = g e)
    (hg_int : ∀ t : ℝ, Integrable (fun e ↦ g (e - t)) μ) {δ : ℝ}
    (hmid_nn : ∀ e : ℝ, 0 ≤ g (e - δ) + g (e + δ) - 2 * g e)
    (hsupp : 0 < μ (Function.support fun e : ℝ ↦ g (e - δ) + g (e + δ) - 2 * g e)) :
    0 < ∫ e, (g (e - δ) - g e) ∂μ := by
  have h0 : Integrable g μ := by simpa only [sub_zero] using hg_int 0
  have hpos_t : Integrable (fun e ↦ g (e + δ)) μ := by
    simpa only [sub_neg_eq_add] using hg_int (-δ)
  have hneg_map : (∫ e : ℝ, g (e + δ) ∂μ) = ∫ e : ℝ, g (e - δ) ∂μ := by
    have haes : AEStronglyMeasurable (fun e : ℝ ↦ g (e - δ)) (Measure.map (fun e : ℝ ↦ -e) μ) := by
      rw [hsym]; exact (hg_int δ).aestronglyMeasurable
    have hm := integral_map (μ := μ) (measurable_neg : Measurable fun e : ℝ ↦ -e).aemeasurable haes
    rw [hsym] at hm
    rw [hm]
    refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
    dsimp only
    rw [show -e - δ = -(e + δ) by ring, hg_even]
  have havg : 2 * ∫ e, (g (e - δ) - g e) ∂μ =
      ∫ e, (g (e - δ) + g (e + δ) - 2 * g e) ∂μ := by
    have hcongr : (∫ e, (g (e - δ) + g (e + δ) - 2 * g e) ∂μ) =
        ∫ e, ((g (e - δ) - g e) + (g (e + δ) - g e)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun e ↦ by ring)
    rw [hcongr, integral_add (f := fun e ↦ g (e - δ) - g e) (g := fun e ↦ g (e + δ) - g e)
        ((hg_int δ).sub h0) (hpos_t.sub h0),
      integral_sub (hg_int δ) h0, integral_sub hpos_t h0, hneg_map]
    ring
  have hdiff_int : Integrable (fun e : ℝ ↦ g (e - δ) + g (e + δ) - 2 * g e) μ :=
    ((hg_int δ).add hpos_t).sub (h0.const_mul 2)
  have hpos_int : 0 < ∫ e, (g (e - δ) + g (e + δ) - 2 * g e) ∂μ := by
    rwa [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hmid_nn) hdiff_int]
  linarith

private lemma location_shift_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} {Y : Ω → ℝ} (hY_meas : Measurable Y) (θ₀ : ℝ)
    (hY_law : Measure.map (fun ω ↦ Y ω - θ₀) P = ν) :
    Measure.map Y P = ν.map (· + θ₀) := by
  have heq : Y = (· + θ₀) ∘ (fun ω ↦ Y ω - θ₀) := by ext ω; simp
  rw [heq, ← Measure.map_map (measurable_add_const θ₀) (hY_meas.sub_const θ₀), hY_law]

private lemma location_shift_integral (ν : Measure ℝ) (θ₀ t : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ y, f (y - t) ∂(ν.map (· + θ₀))) = ∫ e, f (e - (t - θ₀)) ∂ν := by
  have hm := integral_map (μ := ν) (measurable_add_const θ₀).aemeasurable
    (hf.comp (continuous_sub_right t)).aestronglyMeasurable
  simp only [Function.comp_apply] at hm
  rw [hm]
  refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
  ring_nf

private lemma abs_sub_le_abs_add_max {a b : ℝ} (θ : Set.Icc a b) (y : ℝ) :
    |y - (θ : ℝ)| ≤ |y| + max |a| |b| :=
  (abs_sub y (θ : ℝ)).trans (add_le_add le_rfl (abs_le.mpr
    ⟨by linarith [θ.2.1, le_max_left |a| |b|, neg_abs_le a],
      by linarith [θ.2.2, le_max_right |a| |b|, le_abs_self b]⟩))

private lemma integrable_shift_pow_two {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν2 : Integrable (fun e : ℝ ↦ e ^ 2) ν) (c : ℝ) :
    Integrable (fun e : ℝ ↦ (e + c) ^ 2) ν :=
  ((hν2.const_mul 2).add (integrable_const (2 * c ^ 2))).mono'
    ((continuous_id.add continuous_const).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (e - c)])

private lemma integrable_shift_pow_four {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν4 : Integrable (fun e : ℝ ↦ e ^ 4) ν) (c : ℝ) :
    Integrable (fun e : ℝ ↦ (e + c) ^ 4) ν :=
  ((hν4.const_mul 8).add (integrable_const (8 * c ^ 4))).mono'
    ((continuous_id.add continuous_const).pow 4).aestronglyMeasurable
    (Eventually.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
      have h1 : (e + c) ^ 2 ≤ 2 * e ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (e - c)]
      have h2 : ((e + c) ^ 2) ^ 2 ≤ (2 * e ^ 2 + 2 * c ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (e ^ 2 - c ^ 2), show ((e + c) ^ 2) ^ 2 = (e + c) ^ 4 by ring])

private lemma integrable_abs_add_pow_two {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν2 : Integrable (fun e : ℝ ↦ e ^ 2) ν) (c : ℝ) :
    Integrable (fun e : ℝ ↦ (|e| + c) ^ 2) ν :=
  ((hν2.const_mul 2).add (integrable_const (2 * c ^ 2))).mono'
    ((continuous_abs.add continuous_const).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [sq_abs e, sq_nonneg (|e| - c)])

private lemma integrable_abs_add_pow_four {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν4 : Integrable (fun e : ℝ ↦ e ^ 4) ν) (c : ℝ) :
    Integrable (fun e : ℝ ↦ (|e| + c) ^ 4) ν :=
  ((hν4.const_mul 8).add (integrable_const (8 * c ^ 4))).mono'
    ((continuous_abs.add continuous_const).pow 4).aestronglyMeasurable
    (Eventually.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
      have h1 : (|e| + c) ^ 2 ≤ 2 * e ^ 2 + 2 * c ^ 2 := by
        nlinarith [sq_abs e, sq_nonneg (|e| - c)]
      have h2 : ((|e| + c) ^ 2) ^ 2 ≤ (2 * e ^ 2 + 2 * c ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (e ^ 2 - c ^ 2), show ((|e| + c) ^ 2) ^ 2 = (|e| + c) ^ 4 by ring])

/-- Repaired small-`k_n` consistency for symmetric location models: if `Θ = [a, b]` contains `θ₀`,
observations are `Y_i = θ₀ + ε_i` with i.i.d. symmetric noise `ε_i ~ ν` having positive mass on
every interval `(-r, r)` (`r > 0`) and finite second moment, then `populationL1Risk` for the
location score `s(θ; y) = y - θ` is uniquely minimized at `θ₀`. Consequently, for ANY positive
sequence `k_n → 0` (including `k_n ≥ x_n` with `x_n → 0` and `√n x_n → ∞`), the RobHyt
M-estimator converges in probability to `θ₀`. -/
theorem tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : Measure.map (fun e ↦ -e) ν = ν)
    (hpos_mass : ∀ r : ℝ, 0 < r → 0 < ν (Set.Ioo (-r) r))
    (hν2 : Integrable (fun e : ℝ ↦ e ^ 2) ν)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {θ₀ a b : ℝ} (ha : a ≤ θ₀) (hb : θ₀ ≤ b)
    (hY_law : ∀ i, Measure.map (fun ω ↦ Y i ω - θ₀) P = ν)
    (hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_zero : Tendsto k atTop (𝓝 0))
    {θ_hat : ℕ → Ω → Set.Icc a b}
    (hest : ∀ n ω, IsRobhytEstimator Set.univ (k n)
      (fun (θ : Set.Icc a b) (y : ℝ) ↦ y - (θ : ℝ))
      (fun i : Fin (n + 1) ↦ Y i ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (θ_hat n ω) ⟨θ₀, ha, hb⟩}) atTop (𝓝 0) := by
  let μ : Measure ℝ := ν.map (· + θ₀)
  have hν1 : Integrable (fun e : ℝ ↦ |e|) ν :=
    integrable_of_integrable_pow_two continuous_abs.measurable.aestronglyMeasurable
      (fun _ ↦ abs_nonneg _) (by simpa [sq_abs] using hν2)
  have hμ2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := by
    rw [show μ = ν.map (· + θ₀) from rfl,
      integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (measurable_add_const θ₀).aemeasurable]
    exact integrable_shift_pow_two hν2 θ₀
  let s : Set.Icc a b → ℝ → ℝ := fun θ y ↦ y - (θ : ℝ)
  let M_env : ℝ → ℝ := fun y ↦ |y| + max |a| |b|
  have hM_meas : Measurable M_env := continuous_abs.measurable.add measurable_const
  have hM_nn : ∀ y, 0 ≤ M_env y :=
    fun y ↦ add_nonneg (abs_nonneg y) (le_max_of_le_left (abs_nonneg a))
  have hM2 : Integrable (fun y ↦ (M_env y) ^ 2) μ :=
    integrable_abs_add_pow_two hμ2 (max |a| |b|)
  have hL_lip : ∀ (θ θ' : Set.Icc a b) (y : ℝ), |s θ y - s θ' y| ≤ (1 : ℝ) * dist θ θ' :=
    fun θ θ' y ↦ by
      have heq : s θ y - s θ' y = (θ' : ℝ) - (θ : ℝ) := by simp [s]
      rw [heq, one_mul, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hcont : Continuous (populationL1Risk μ s) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ Metric.continuousAt_iff.mpr fun η hη ↦ ?_
    refine ⟨η, hη, fun {θ'} hdist ↦ ?_⟩
    rw [Real.dist_eq, populationL1Risk_apply, populationL1Risk_apply]
    have hμ1 : Integrable (fun y : ℝ ↦ |y|) μ :=
      integrable_of_integrable_pow_two continuous_abs.measurable.aestronglyMeasurable
        (fun _ ↦ abs_nonneg _) (by simpa [sq_abs] using hμ2)
    have hint (θ'' : Set.Icc a b) : Integrable (fun y ↦ |s θ'' y|) μ :=
      (hμ1.add (integrable_const (max |a| |b|))).mono'
        (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; dsimp only [Pi.add_apply]
          exact abs_sub_le_abs_add_max θ'' y)
    rw [← integral_sub (hint θ') (hint θ)]
    have h2 : ∫ y, abs (|s θ' y| - |s θ y|) ∂μ ≤ ∫ _ : ℝ, dist θ' θ ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const _) (Eventually.of_forall fun y ↦ by
          simpa using (abs_abs_sub_abs_le_abs_sub (s θ' y) (s θ y)).trans (hL_lip θ' θ y))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
    exact (abs_integral_le_integral_abs (μ := μ) (f := fun y ↦ |s θ' y| - |s θ y|)).trans_lt
      (h2.trans_lt hdist)
  have huniq : ∀ θ : Set.Icc a b, θ ≠ ⟨θ₀, ha, hb⟩ →
      populationL1Risk μ s ⟨θ₀, ha, hb⟩ < populationL1Risk μ s θ := by
    intro θ hne
    have hδ : (θ : ℝ) - θ₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
    have htabs (t : ℝ) : Integrable (fun e : ℝ ↦ |e - t|) ν :=
      (hν1.add (integrable_const |t|)).mono'
        (continuous_id.sub continuous_const).abs.aestronglyMeasurable
        (Eventually.of_forall fun e ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; dsimp only [Pi.add_apply]
          exact (abs_sub e t).trans (by linarith))
    have hmid_nn (e : ℝ) : 0 ≤ |e - ((θ : ℝ) - θ₀)| + |e + ((θ : ℝ) - θ₀)| - 2 * |e| := by
      have h := abs_add_le (e - ((θ : ℝ) - θ₀)) (e + ((θ : ℝ) - θ₀))
      rw [show e - ((θ : ℝ) - θ₀) + (e + ((θ : ℝ) - θ₀)) = 2 * e by ring,
        abs_mul, abs_of_pos zero_lt_two] at h
      linarith
    have hsupp : 0 < ν (Function.support fun e : ℝ ↦
        |e - ((θ : ℝ) - θ₀)| + |e + ((θ : ℝ) - θ₀)| - 2 * |e|) := by
      refine (hpos_mass |(θ : ℝ) - θ₀| (abs_pos.mpr hδ)).trans_le (measure_mono fun e he ↦ ?_)
      have he_abs : |e| < |(θ : ℝ) - θ₀| := abs_lt.mpr he
      have hval : |e - ((θ : ℝ) - θ₀)| + |e + ((θ : ℝ) - θ₀)| - 2 * |e| =
          2 * (|(θ : ℝ) - θ₀| - |e|) := by
        rcases le_total 0 ((θ : ℝ) - θ₀) with hδ0 | hδ0
        · rw [abs_of_nonneg hδ0] at he_abs ⊢
          rw [abs_of_nonpos (by linarith [(abs_lt.mp he_abs).2]),
            abs_of_nonneg (by linarith [(abs_lt.mp he_abs).1])]
          rcases le_total 0 e with he0 | he0
          · rw [abs_of_nonneg he0]; ring
          · rw [abs_of_nonpos he0]; linarith
        · rw [abs_of_nonpos hδ0] at he_abs ⊢
          rw [abs_of_nonneg (by linarith [(abs_lt.mp he_abs).1]),
            abs_of_nonpos (by linarith [(abs_lt.mp he_abs).2])]
          rcases le_total 0 e with he0 | he0
          · rw [abs_of_nonneg he0]; linarith
          · rw [abs_of_nonpos he0]; ring
      rw [Function.mem_support, hval]; linarith
    have hpos := integral_sub_pos_of_symmetric_midpoint hsym abs_neg htabs hmid_nn hsupp
    rw [populationL1Risk_apply, populationL1Risk_apply,
      location_shift_integral ν θ₀ θ₀ continuous_abs,
      location_shift_integral ν θ₀ (θ : ℝ) continuous_abs]
    simp only [sub_self, sub_zero] at hpos ⊢
    rw [integral_sub (htabs _) hν1] at hpos; linarith
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc a b) := ⟨⟨θ₀, ha, hb⟩⟩
  exact corol_sym_repaired_of_tendsto_zero_l1_identifiable hY_meas
    (fun i ↦ location_shift_law (hY_meas i) θ₀ (hY_law i)) hY_indep
    (fun θ ↦ measurable_id.sub measurable_const) hM_meas hM_nn abs_sub_le_abs_add_max hM2
    measurable_const (fun _ ↦ zero_le_one) hL_lip (integrable_const (1 : ℝ))
    hcont huniq hk_pos hk_zero hest hε

/-- Concrete `k > 0` population RobHyt strict-uniqueness lemma for symmetric location models:
for every fixed `k > 0`, `populationRobhytRisk k μ (fun θ y ↦ y - θ)` is strictly minimized at
`θ₀` when `Y_i - θ₀ ~ ν` is symmetric with finite first moment. -/
theorem populationRobhytRisk_symmetricLocation_lt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : Measure.map (fun e ↦ -e) ν = ν)
    (hν1 : Integrable (fun e : ℝ ↦ |e|) ν)
    (θ₀ : ℝ) {k : ℝ} (hk : 0 < k) {θ : ℝ} (hne : θ ≠ θ₀) :
    populationRobhytRisk k (ν.map (· + θ₀)) (fun t y ↦ y - t) θ₀ <
      populationRobhytRisk k (ν.map (· + θ₀)) (fun t y ↦ y - t) θ := by
  have hloss_cont : Continuous (robhytLoss k) := (differentiable_robhytLoss hk.ne').continuous
  have hloss_nu (t : ℝ) : Integrable (fun e ↦ robhytLoss k (e - t)) ν :=
    ((hν1.add (integrable_const |t|)).const_mul k).mono'
      (hloss_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (robhytLoss_nonneg k _)]
        dsimp only [Pi.mul_apply, Pi.add_apply]
        exact (robhytLoss_le_linear hk _).trans (mul_le_mul_of_nonneg_left (abs_sub e t) hk.le))
  have hδ : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hsc_pos (e : ℝ) :
      0 < robhytLoss k (e - (θ - θ₀)) + robhytLoss k (e + (θ - θ₀)) - 2 * robhytLoss k e := by
    have hne' : e - (θ - θ₀) ≠ e + (θ - θ₀) := fun heq ↦ hδ (by linarith)
    have hsc := (strictConvexOn_robhytLoss hk).2 (Set.mem_univ _) (Set.mem_univ _) hne'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (e - (θ - θ₀)) + (1 / 2 : ℝ) • (e + (θ - θ₀)) = e by
      simp only [smul_eq_mul]; ring] at hsc
    simp only [smul_eq_mul] at hsc; linarith
  have hsupp : 0 < ν (Function.support fun e : ℝ ↦
      robhytLoss k (e - (θ - θ₀)) + robhytLoss k (e + (θ - θ₀)) - 2 * robhytLoss k e) := by
    have huniv : (Function.support fun e : ℝ ↦
        robhytLoss k (e - (θ - θ₀)) + robhytLoss k (e + (θ - θ₀)) - 2 * robhytLoss k e) =
        Set.univ :=
      Set.eq_univ_of_forall fun e ↦ Function.mem_support.mpr (hsc_pos e).ne'
    rw [huniv, measure_univ]
    exact zero_lt_one
  have hpos := integral_sub_pos_of_symmetric_midpoint hsym (robhytLoss_neg k) hloss_nu
    (fun e ↦ (hsc_pos e).le) hsupp
  have h0 : Integrable (fun e ↦ robhytLoss k e) ν := by simpa only [sub_zero] using hloss_nu 0
  rw [integral_sub (hloss_nu (θ - θ₀)) h0] at hpos
  rw [populationRobhytRisk_apply, populationRobhytRisk_apply,
    location_shift_integral ν θ₀ θ₀ hloss_cont,
    location_shift_integral ν θ₀ θ hloss_cont]
  simp only [sub_self, sub_zero]
  linarith

/-- Large-`k_n` consistency for symmetric location models instantiating Proposition 1
(`k_n → ∞`) when `Y_i - θ₀ ~ ν` is symmetric with finite fourth moment. -/
theorem tendsto_robhytEstimator_symmetricLocation_of_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : Measure.map (fun e ↦ -e) ν = ν)
    (hν4 : Integrable (fun e : ℝ ↦ e ^ 4) ν)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {θ₀ a b : ℝ} (ha : a ≤ θ₀) (hb : θ₀ ≤ b)
    (hY_law : ∀ i, Measure.map (fun ω ↦ Y i ω - θ₀) P = ν)
    (hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    {θ_hat : ℕ → Ω → Set.Icc a b}
    (hest : ∀ n ω, IsRobhytEstimator Set.univ (k n)
      (fun (θ : Set.Icc a b) (y : ℝ) ↦ y - (θ : ℝ))
      (fun i : Fin (n + 1) ↦ Y i ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (θ_hat n ω) ⟨θ₀, ha, hb⟩}) atTop (𝓝 0) := by
  let μ : Measure ℝ := ν.map (· + θ₀)
  have habs4_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hν2 : Integrable (fun e : ℝ ↦ e ^ 2) ν := by
    simpa only [sq_abs] using integrable_pow_two_of_integrable_pow_four
      continuous_abs.measurable.aestronglyMeasurable (by simpa only [habs4_eq] using hν4)
  have hν1 : Integrable (fun e : ℝ ↦ |e|) ν :=
    integrable_of_integrable_pow_two continuous_abs.measurable.aestronglyMeasurable
      (fun _ ↦ abs_nonneg _) (by simpa [sq_abs] using hν2)
  have hμ4 : Integrable (fun y : ℝ ↦ y ^ 4) μ := by
    rw [show μ = ν.map (· + θ₀) from rfl,
      integrable_map_measure (continuous_pow 4).aestronglyMeasurable
        (measurable_add_const θ₀).aemeasurable]
    exact integrable_shift_pow_four hν4 θ₀
  have hμ2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := by
    simpa only [sq_abs] using integrable_pow_two_of_integrable_pow_four
      continuous_abs.measurable.aestronglyMeasurable (by simpa only [habs4_eq] using hμ4)
  have hμ1 : Integrable (fun y : ℝ ↦ |y|) μ :=
    integrable_of_integrable_pow_two continuous_abs.measurable.aestronglyMeasurable
      (fun _ ↦ abs_nonneg _) (by simpa [sq_abs] using hμ2)
  let s : Set.Icc a b → ℝ → ℝ := fun θ y ↦ y - (θ : ℝ)
  let M_env : ℝ → ℝ := fun y ↦ |y| + max |a| |b|
  have hM_meas : Measurable M_env := continuous_abs.measurable.add measurable_const
  have hM_nn : ∀ y, 0 ≤ M_env y :=
    fun y ↦ add_nonneg (abs_nonneg y) (le_max_of_le_left (abs_nonneg a))
  have hM4 : Integrable (fun y ↦ (M_env y) ^ 4) μ :=
    integrable_abs_add_pow_four hμ4 (max |a| |b|)
  have hL_lip : ∀ (θ θ' : Set.Icc a b) (y : ℝ), |s θ y - s θ' y| ≤ (1 : ℝ) * dist θ θ' :=
    fun θ θ' y ↦ by
      have heq : s θ y - s θ' y = (θ' : ℝ) - (θ : ℝ) := by simp [s]
      rw [heq, one_mul, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hcont : Continuous (populationL2Risk μ s) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ Metric.continuousAt_iff.mpr fun η hη ↦ ?_
    let C : ℝ := 2 * ((∫ y, |y| ∂μ) + max |a| |b|) + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ ∫ y, |y| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      have h2 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      positivity
    refine ⟨η / C, div_pos hη hC_pos, fun {θ'} hdist ↦ ?_⟩
    rw [Real.dist_eq, populationL2Risk_apply, populationL2Risk_apply]
    have hint (θ'' : Set.Icc a b) : Integrable (fun y ↦ (s θ'' y) ^ 2) μ :=
      (integrable_abs_add_pow_two hμ2 (max |a| |b|)).mono'
        ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; dsimp [s]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_abs_add_max θ'' y) 2)
    rw [← integral_sub (hint θ') (hint θ)]
    have h2 : ∫ y, |(s θ' y) ^ 2 - (s θ y) ^ 2| ∂μ ≤ ∫ y, (2 * dist θ' θ) * M_env y ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((hμ1.add (integrable_const (max |a| |b|))).const_mul _)
        (Eventually.of_forall fun y ↦ by
          have hlip := abs_sq_sub_sq_le_of_lip
            (abs_sub_le_abs_add_max θ' y) (abs_sub_le_abs_add_max θ y) (hL_lip θ' θ y)
          linarith)
    rw [integral_const_mul, integral_add hμ1 (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h2
    have hC_ge : 2 * ((∫ y, |y| ∂μ) + max |a| |b|) ≤ C := by dsimp [C]; linarith
    have h3 : (2 * dist θ' θ) * ((∫ y, |y| ∂μ) + max |a| |b|) ≤ C * dist θ' θ := by
      have hre : (2 * dist θ' θ) * ((∫ y, |y| ∂μ) + max |a| |b|) =
          (2 * ((∫ y, |y| ∂μ) + max |a| |b|)) * dist θ' θ := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right hC_ge dist_nonneg
    have habs_int :
        |∫ y, ((s θ' y) ^ 2 - (s θ y) ^ 2) ∂μ| ≤ ∫ y, |(s θ' y) ^ 2 - (s θ y) ^ 2| ∂μ :=
      abs_integral_le_integral_abs
    calc
      |∫ y, ((s θ' y) ^ 2 - (s θ y) ^ 2) ∂μ|
          ≤ ∫ y, |(s θ' y) ^ 2 - (s θ y) ^ 2| ∂μ := habs_int
      _ ≤ C * dist θ' θ := h2.trans (by linarith)
      _ < C * (η / C) := mul_lt_mul_of_pos_left hdist hC_pos
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  have huniq : ∀ θ : Set.Icc a b, θ ≠ ⟨θ₀, ha, hb⟩ →
      populationL2Risk μ s ⟨θ₀, ha, hb⟩ < populationL2Risk μ s θ := by
    intro θ hne
    have hδ : (θ : ℝ) - θ₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
    have hneg_e : (∫ e : ℝ, e ∂ν) = 0 := by
      have hm := integral_map (μ := ν) (measurable_neg : Measurable fun e : ℝ ↦ -e).aemeasurable
        continuous_id.aestronglyMeasurable
      rw [hsym] at hm; simp only [id_eq, integral_neg (fun x : ℝ ↦ x)] at hm; linarith
    have he_int : Integrable (fun e : ℝ ↦ e) ν :=
      hν1.mono' continuous_id.aestronglyMeasurable (Eventually.of_forall fun e ↦ by simp)
    have hquad (d : ℝ) : (∫ e : ℝ, (e - d) ^ 2 ∂ν) = (∫ e : ℝ, e ^ 2 ∂ν) + d ^ 2 := by
      have hcongr : (∫ e : ℝ, (e - d) ^ 2 ∂ν) = ∫ e : ℝ, (e ^ 2 + ((-2 * d) * e + d ^ 2)) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun e ↦ by ring)
      rw [hcongr,
        integral_add (f := fun e : ℝ ↦ e ^ 2) (g := fun e : ℝ ↦ (-2 * d) * e + d ^ 2)
          hν2 ((he_int.const_mul (-2 * d)).add (integrable_const _)),
        integral_add (f := fun e : ℝ ↦ (-2 * d) * e) (g := fun _ : ℝ ↦ d ^ 2)
          (he_int.const_mul (-2 * d)) (integrable_const _),
        integral_const_mul, hneg_e, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [populationL2Risk_apply, populationL2Risk_apply,
      location_shift_integral ν θ₀ θ₀ (continuous_pow 2),
      location_shift_integral ν θ₀ (θ : ℝ) (continuous_pow 2),
      hquad (θ₀ - θ₀), hquad ((θ : ℝ) - θ₀)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [sq_pos_of_ne_zero hδ]
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc a b) := ⟨⟨θ₀, ha, hb⟩⟩
  exact prop_consistency_of_iid hY_meas
    (fun i ↦ location_shift_law (hY_meas i) θ₀ (hY_law i)) hY_indep
    (fun θ ↦ measurable_id.sub measurable_const) hM_meas hM_nn abs_sub_le_abs_add_max hM4
    measurable_const (fun _ ↦ zero_le_one) hL_lip
    ((integrable_const (1 : ℝ)).congr (Eventually.of_forall fun _ ↦ by norm_num))
    hcont huniq hk_pos hk_top hest hε

/-- Concrete Gaussian location consistency witness instantiating the repaired small-`k_n`
Corollary 1 (`k_n → 0`) for i.i.d. draws `Y_i ~ N(θ₀, σ^2)` on `Θ = [a, b]` with `σ^2 > 0` and
`a ≤ θ₀ ≤ b`. -/
theorem gaussianLocation_consistency_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} (hv : v ≠ 0) {θ₀ a b : ℝ} (ha : a ≤ θ₀) (hb : θ₀ ≤ b)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, Measure.map (fun ω ↦ Y i ω - θ₀) P = gaussianReal 0 v)
    (hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_zero : Tendsto k atTop (𝓝 0))
    {θ_hat : ℕ → Ω → Set.Icc a b}
    (hest : ∀ n ω, IsRobhytEstimator Set.univ (k n)
      (fun (θ : Set.Icc a b) (y : ℝ) ↦ y - (θ : ℝ))
      (fun i : Fin (n + 1) ↦ Y i ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (θ_hat n ω) ⟨θ₀, ha, hb⟩}) atTop (𝓝 0) := by
  have hv2 : Integrable (fun e : ℝ ↦ e ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hsym : Measure.map (fun e : ℝ ↦ -e) (gaussianReal 0 v) = gaussianReal 0 v := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := v))
  have hpos_mass : ∀ r : ℝ, 0 < r → 0 < gaussianReal 0 v (Set.Ioo (-r) r) := by
    intro r hr
    rw [gaussianReal_apply_eq_integral 0 hv, ENNReal.ofReal_pos]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 v x)
      (integrable_gaussianPDFReal 0 v).integrableOn]
    have hsub : Set.Ioo (-r) r ⊆ Function.support (gaussianPDFReal 0 v) ∩ Set.Ioo (-r) r :=
      fun x hx ↦ ⟨(gaussianPDFReal_pos 0 v x hv).ne', hx⟩
    have hvol : 0 < volume (Set.Ioo (-r) r) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol.trans_le (measure_mono hsub)
  exact tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero
    hsym hpos_mass hv2 hY_meas ha hb hY_law hY_indep hk_pos hk_zero hest hε

end Papers.arxiv_2108_08266
