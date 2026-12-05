module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.CalculusAndSumBounds
public import Papers.arxiv_2110_14109.StochasticDecomposition

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motivation: Coordinate-Wise Optimal and Inverse Time SGD on Diagonal Hessians

Formalizes Section 2 (`sec:motiv`, `main.tex:402-486`, Appendix B `main.tex:1923-2004`) for
diagonal Hessians `H = Matrix.diagonal lam`:
* Coordinate-wise `L²` measurability, orthogonality, one-step variance recursion (`eq:proc_j`), and
  unrolled bound `sgdCoordIterate_diagonal_le`.
* Coordinate-wise optimal schedule `coordOptSchedule` and convergence bounds
  `sgdCoord_optimal_bound` (`prop:sgd_opt_coord`, `eq:diag`) and `sgdCoord_optimal_rate`
  (`eq:rate_coord`).
* Inverse time schedule `inverseTimeSchedule₁` bounds `sgdInverseTime_bound` (`prop:sgd_tinv`) and
  `sgdInverseTime_rate` (`eq:rate_opt`).

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 2 (`main.tex:416-486`) and Appendix B (`main.tex:1923-2004`): `eq:proc_j`,
  `prop:sgd_opt_coord` (`eq:diag`), `eq:rate_coord`, `prop:sgd_tinv`, `eq:rate_opt`.
  The proof of `sgdInverseTime_bound` uses Bernoulli's inequality `(1 - r y)^2 ≤ (1 - y)^(2r)`
  to establish the telescoping contraction over `i = k + 1, ..., t`.
-/

public section

namespace Papers.arxiv_2110_14109

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Coordinate-wise L² measurability, orthogonality, and diagonal recursion (`eq:proc_j`) -/

section CoordL2AndRecursion

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
  exact Finset.sum_induction f (fun g ↦ Integrable g P) (fun _ _ ha hb ↦ ha.add hb)
    (integrable_zero _ _ _) hf

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp)) (integrable_finset_sum' P s f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
  exact Finset.sum_induction f (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero hf

private lemma memLp_mul_of_indep {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ P) {f g : Ω → ℝ}
    (hf_m : @Measurable Ω ℝ m₁ inferInstance f) (hg_m : @Measurable Ω ℝ m₂ inferInstance g)
    (hf_L2 : MemLp f 2 P) (hg_L2 : MemLp g 2 P) : MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfm : @Measurable Ω ℝ mΩ inferInstance f := hf_m.mono (ma' := mΩ) hm₁ le_rfl
  have hgm : @Measurable Ω ℝ mΩ inferInstance g := hg_m.mono (ma' := mΩ) hm₂ le_rfl
  refine (@memLp_two_iff_integrable_sq Ω mΩ P _ (hfm.mul hgm).aestronglyMeasurable).mpr ?_
  exact ((((IndepFun_iff_Indep f g P).mpr (indep_of_indep_of_le hind
      (measurable_iff_comap_le.mp hf_m) (measurable_iff_comap_le.mp hg_m))).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp hf_L2)
    ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp hg_L2)).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp; ring)

private lemma integral_mul_eq_zero_of_indep_mean_zero {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {X Y : Ω → ℝ}
    (hX_m : @Measurable Ω ℝ m₁ inferInstance X) (hY_m : @Measurable Ω ℝ m₂ inferInstance Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P) (hX_mean : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧ ∫ ω, X ω * Y ω ∂P = 0 := by
  have hXY := (IndepFun_iff_Indep X Y P).mpr
    (indep_of_indep_of_le hind (measurable_iff_comap_le.mp hX_m) (measurable_iff_comap_le.mp hY_m))
  refine ⟨hXY.integrable_mul hX_int hY_int, ?_⟩
  rw [hXY.integral_fun_mul_eq_mul_integral (hX_m.mono (ma' := mΩ) hm₁ le_rfl).aestronglyMeasurable
    (hY_m.mono (ma' := mΩ) hm₂ le_rfl).aestronglyMeasurable]
  change (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) = 0; rw [hX_mean, zero_mul]

section PrivateCoordL2
variable {Ω : Type*} {d : ℕ}
  (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)

@[instance_reducible] private def coordStepMS (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (H_samp ω t, b_samp ω t)) inferInstance

@[instance_reducible] private def coordFilt (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iio t, coordStepMS H_samp b_samp s

private lemma coordFilt_mono : Monotone (coordFilt H_samp b_samp) := fun _ _ hst ↦ iSup₂_le
  fun u hu ↦ le_iSup₂_of_le (f := fun s _ ↦ coordStepMS H_samp b_samp s) u
    (lt_of_lt_of_le hu hst) le_rfl

private lemma step_le_coordFilt_succ (t : ℕ) :
    coordStepMS H_samp b_samp t ≤ coordFilt H_samp b_samp (t + 1) :=
  le_iSup₂_of_le (f := fun s _ ↦ coordStepMS H_samp b_samp s) t (Nat.lt_succ_self t) le_rfl

private lemma measurable_H_entry_at (t : ℕ) (i j : Fin d) :
    @Measurable Ω ℝ (coordStepMS H_samp b_samp t) inferInstance (fun ω ↦ H_samp ω t i j) :=
  ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).comp
    (measurable_iff_comap_le.2 le_rfl)

private lemma measurable_b_entry_at (t : ℕ) (i : Fin d) :
    @Measurable Ω ℝ (coordStepMS H_samp b_samp t) inferInstance (fun ω ↦ b_samp ω t i) :=
  ((measurable_pi_apply (X := fun _ : Fin d ↦ ℝ) i).comp measurable_snd).comp
    (measurable_iff_comap_le.2 (le_rfl : coordStepMS H_samp b_samp t ≤ _))

section WithProb
variable [mΩ : MeasurableSpace Ω] (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
  (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
include hHm hbm

private lemma coordStepMS_le (t : ℕ) : coordStepMS H_samp b_samp t ≤ mΩ :=
  measurable_iff_comap_le.mp
    ((Measurable.of_eval_matrix _ (hHm t)).prodMk (Measurable.of_eval (hbm t)))

private lemma coordFilt_le (t : ℕ) : coordFilt H_samp b_samp t ≤ mΩ :=
  iSup₂_le fun s _ ↦ coordStepMS_le H_samp b_samp hHm hbm s

variable (P : Measure Ω) (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
  (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
  (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
include P hindep

private lemma indep_step_coordFilt (t : ℕ) :
    Indep (coordStepMS H_samp b_samp t) (coordFilt H_samp b_samp t) P := by
  simpa [coordFilt] using indep_iSup_of_disjoint (coordStepMS_le H_samp b_samp hHm hbm)
    hindep.iIndep (Set.disjoint_singleton_left.mpr (Set.notMem_Iio.mpr le_rfl))

include hHL2 in
private lemma coordMatMul_measurable_and_memLp (t : ℕ) {w : Ω → Fin d → ℝ}
    (hw_m : ∀ k, @Measurable Ω ℝ (coordFilt H_samp b_samp t) inferInstance (fun ω ↦ w ω k))
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w ω k) 2 P) (j : Fin d) :
    @Measurable Ω ℝ (coordFilt H_samp b_samp (t + 1)) inferInstance
      (fun ω ↦ (H_samp ω t *ᵥ w ω) j) ∧ MemLp (fun ω ↦ (H_samp ω t *ᵥ w ω) j) 2 P := by
  rw [show (fun ω ↦ (H_samp ω t *ᵥ w ω) j) = fun ω ↦ ∑ k : Fin d, H_samp ω t j k * w ω k by
    ext ω; simp [Matrix.mulVec, dotProduct]]
  refine ⟨Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_H_entry_at H_samp b_samp t j k).mono
        (step_le_coordFilt_succ H_samp b_samp t) le_rfl).mul
      ((hw_m k).mono (coordFilt_mono H_samp b_samp (Nat.le_succ t)) le_rfl),
    memLp_finset_sum_real Finset.univ _ fun k _ ↦ memLp_mul_of_indep _ _
      (coordStepMS_le H_samp b_samp hHm hbm t) (coordFilt_le H_samp b_samp hHm hbm t)
      (indep_step_coordFilt H_samp b_samp hHm hbm P hindep t)
      (measurable_H_entry_at H_samp b_samp t j k) (hw_m k) (hHL2 t j k) (hw_L2 k)⟩

variable [IsProbabilityMeasure P]
include hHL2 hbL2

private lemma sgdCoordIterate_measurable_and_memLp (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (t : ℕ) :
    ∀ j, @Measurable Ω ℝ (coordFilt H_samp b_samp t) inferInstance
        (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ t j) ∧
      MemLp (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ t j) 2 P := by
  induction t with
  | zero =>
    intro j; simp only [sgdCoordIterate_zero]; exact ⟨measurable_const, memLp_const (w₀ j)⟩
  | succ t ih =>
    intro j; let w ω := sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ t
    have hmul := coordMatMul_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 t
      (fun k ↦ (ih k).1) (fun k ↦ (ih k).2) j
    rw [show (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ (t + 1) j) = fun ω ↦
        w ω j - η t j * ((H_samp ω t *ᵥ w ω) j - b_samp ω t j) by
      ext ω; simp [w, sgdCoordIterate_succ]]
    exact ⟨((ih j).1.mono (coordFilt_mono H_samp b_samp (Nat.le_succ t)) le_rfl).sub
      (measurable_const.mul (hmul.1.sub ((measurable_b_entry_at H_samp b_samp t j).mono
        (step_le_coordFilt_succ H_samp b_samp t) le_rfl))),
      (ih j).2.sub ((hmul.2.sub (hbL2 t j)).const_mul (η t j))⟩

private lemma sgdCoordIterate_noiseVec_measurable_and_memLp (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (τ : ℕ) (j : Fin d) :
    @Measurable Ω ℝ (coordFilt H_samp b_samp (τ + 1)) inferInstance
      (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ) j) ∧
    MemLp (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ) j) 2 P := by
  let w ω := sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ
  have hw := sgdCoordIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ τ
  have hmul := coordMatMul_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 τ
    (fun k ↦ (hw k).1) (fun k ↦ (hw k).2) j
  rw [show (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω) j) = fun ω ↦
      ((∑ k : Fin d, H j k * w ω k) - b j) - ((H_samp ω τ *ᵥ w ω) j - b_samp ω τ j) by
      ext ω; simp [noiseVec_apply, Matrix.mulVec, dotProduct]]
  exact ⟨((Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
      ((hw k).1.mono (coordFilt_mono H_samp b_samp (Nat.le_succ τ)) le_rfl)).sub
      measurable_const).sub (hmul.1.sub ((measurable_b_entry_at H_samp b_samp τ j).mono
      (step_le_coordFilt_succ H_samp b_samp τ) le_rfl)),
    ((memLp_finset_sum_real Finset.univ (fun k ω ↦ H j k * w ω k)
      (fun k _ ↦ (hw k).2.const_mul (H j k))).sub (memLp_const (b j))).sub
      (hmul.2.sub (hbL2 τ j))⟩

private lemma integral_past_mul_sgdCoordIterate_noiseVec_eq_zero (η : ℕ → Fin d → ℝ)
    (w₀ : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) {τ : ℕ} (g : Ω → ℝ)
    (hg_m : @Measurable Ω ℝ (coordFilt H_samp b_samp τ) inferInstance g)
    (hg_L2 : MemLp g 2 P) (j : Fin d) :
    ∫ ω, g ω * noiseVec H b (H_samp ω τ) (b_samp ω τ)
      (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ) j ∂P = 0 := by
  let w ω := sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ
  have hw := sgdCoordIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ τ
  have hm_le := coordStepMS_le H_samp b_samp hHm hbm τ
  have hf_le := coordFilt_le H_samp b_samp hHm hbm τ
  have hind := indep_step_coordFilt H_samp b_samp hHm hbm P hindep τ
  have hHi (k) := (hHL2 τ j k).integrable one_le_two
  have hbi := (hbL2 τ j).integrable one_le_two
  rw [show (fun ω ↦ g ω * noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω) j) = fun ω ↦
      (∑ k : Fin d, (H j k - H_samp ω τ j k) * (g ω * w ω k)) -
        (b j - b_samp ω τ j) * g ω from funext fun ω ↦ by
    simp only [w, noiseVec_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [mul_sub, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_sub_sub_comm,
      ← Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)]
  have h1 (k : Fin d) := integral_mul_eq_zero_of_indep_mean_zero _ _ hm_le hf_le hind
    (X := fun ω ↦ H j k - H_samp ω τ j k) (Y := fun ω ↦ g ω * w ω k)
    (measurable_const.sub (measurable_H_entry_at H_samp b_samp τ j k)) (hg_m.mul (hw k).1)
    ((integrable_const _).sub (hHi k)) (memLp_one_iff_integrable.mp (hg_L2.mul (hw k).2))
    (by rw [integral_sub (integrable_const _) (hHi k), integral_const, hH_mean]; simp)
  have h2 := integral_mul_eq_zero_of_indep_mean_zero _ _ hm_le hf_le hind
    (X := fun ω ↦ b j - b_samp ω τ j) (Y := g)
    (measurable_const.sub (measurable_b_entry_at H_samp b_samp τ j)) hg_m
    ((integrable_const _).sub hbi) (hg_L2.integrable one_le_two)
    (by rw [integral_sub (integrable_const _) hbi, integral_const, hb_mean]; simp)
  rw [integral_sub (integrable_finset_sum' P Finset.univ _ fun k _ ↦ (h1 k).1) h2.1,
    integral_finset_sum' P Finset.univ _ fun k _ ↦ (h1 k).1, h2.2, sub_zero]
  exact Finset.sum_eq_zero fun k _ ↦ (h1 k).2

end WithProb
end PrivateCoordL2

/-- Every coordinate of `sgdCoordIterate` at time `t` lies in `L²(P)`. -/
theorem sgdCoordIterate_memLp_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) (t : ℕ) (j : Fin d) :
    MemLp (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ t j) 2 P :=
  (sgdCoordIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ t j).2

/-- Every coordinate of the noise vector along `sgdCoordIterate` at step `τ` lies in `L²(P)`. -/
theorem sgdCoordIterate_noiseVec_memLp_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) (τ : ℕ) (j : Fin d) :
    MemLp (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
      (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ) j) 2 P :=
  (sgdCoordIterate_noiseVec_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2
    η w₀ H b τ j).2

/-- Orthogonality between `sgdCoordIterate` error and current-step noise: `𝔼[(w_{τ,j} - w_{*,j})
* n_{τ,j}] = 0`. -/
theorem integral_sgdCoordIterate_sub_mul_noiseVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b w_star : Fin d → ℝ)
    (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (τ : ℕ) (j : Fin d) :
    ∫ ω, (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ j - w_star j) *
      noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdCoordIterate (H_samp ω) (b_samp ω) η w₀ τ) j ∂P = 0 := by
  have hw := sgdCoordIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ τ j
  exact integral_past_mul_sgdCoordIterate_noiseVec_eq_zero H_samp b_samp hHm hbm P hindep hHL2 hbL2
    η w₀ H b hH_mean hb_mean _ (hw.1.sub measurable_const) (hw.2.sub (memLp_const (w_star j))) j

/-- Exact one-step coordinate-wise variance recursion (`eq:proc_j` equality) for diagonal `H`. -/
theorem sgdCoordIterate_diagonal_step_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (η : ℕ → Fin d → ℝ) (w₁ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (τ : ℕ) (j : Fin d) :
    ∫ ω, (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ (τ + 1) j - w_star j) ^ 2 ∂P =
      (1 - η τ j * lam j) ^ 2 *
        ∫ ω, (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ τ j - w_star j) ^ 2 ∂P +
      (η τ j) ^ 2 * ∫ ω, (noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ τ) j) ^ 2 ∂P := by
  subst hH_diag
  let w ω := sgdCoordIterate (H_samp ω) (b_samp ω) η w₁
  let n ω := noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ) (w ω τ)
  have hpath (ω : Ω) : (w ω (τ + 1) j - w_star j) ^ 2 =
      (1 - η τ j * lam j) ^ 2 * (w ω τ j - w_star j) ^ 2 +
        2 * (1 - η τ j * lam j) * η τ j * ((w ω τ j - w_star j) * n ω j) +
        (η τ j) ^ 2 * (n ω j) ^ 2 := by
    have hstep : w ω (τ + 1) j - w_star j =
        (1 - η τ j * lam j) * (w ω τ j - w_star j) + η τ j * n ω j := by
      have hbj : b j = lam j * w_star j := by
        simpa [Matrix.mulVec_diagonal] using (congrFun hw j).symm
      simp only [w, n, sgdCoordIterate_succ, noiseVec_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
        hbj]
      ring
    rw [hstep]; ring
  have heL2 : MemLp (fun ω ↦ w ω τ j - w_star j) 2 P :=
    (sgdCoordIterate_memLp_two P H_samp b_samp η w₁ hindep hHm hbm hHL2 hbL2 τ j).sub
      (memLp_const (w_star j))
  have hnL2 : MemLp (fun ω ↦ n ω j) 2 P :=
    sgdCoordIterate_noiseVec_memLp_two P H_samp b_samp (Matrix.diagonal lam) b η w₁
      hindep hHm hbm hHL2 hbL2 τ j
  have he_sq_int : Integrable (fun ω ↦ (w ω τ j - w_star j) ^ 2) P :=
    (memLp_two_iff_integrable_sq heL2.aestronglyMeasurable).mp heL2
  have hn_sq_int : Integrable (fun ω ↦ (n ω j) ^ 2) P :=
    (memLp_two_iff_integrable_sq hnL2.aestronglyMeasurable).mp hnL2
  have hcross_int : Integrable (fun ω ↦ (w ω τ j - w_star j) * n ω j) P :=
    memLp_one_iff_integrable.mp (heL2.mul hnL2)
  have hcross0 : ∫ ω, (w ω τ j - w_star j) * n ω j ∂P = 0 :=
    integral_sgdCoordIterate_sub_mul_noiseVec_eq_zero P H_samp b_samp (Matrix.diagonal lam) b
      w_star η w₁ hindep hHm hbm hHL2 hbL2 hH_mean hb_mean τ j
  have hpath_raw (ω : Ω) :
      (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ (τ + 1) j - w_star j) ^ 2 =
        (1 - η τ j * lam j) ^ 2 * (w ω τ j - w_star j) ^ 2 +
          2 * (1 - η τ j * lam j) * η τ j * ((w ω τ j - w_star j) * n ω j) +
          (η τ j) ^ 2 * (n ω j) ^ 2 :=
    hpath ω
  simp_rw [hpath_raw]
  have h1 : Integrable (fun ω ↦ (1 - η τ j * lam j) ^ 2 * (w ω τ j - w_star j) ^ 2) P :=
    he_sq_int.const_mul _
  have h2 : Integrable
      (fun ω ↦ 2 * (1 - η τ j * lam j) * η τ j * ((w ω τ j - w_star j) * n ω j)) P :=
    hcross_int.const_mul _
  have h3 : Integrable (fun ω ↦ (η τ j) ^ 2 * (n ω j) ^ 2) P := hn_sq_int.const_mul _
  have h12 : Integrable (fun ω ↦ (1 - η τ j * lam j) ^ 2 * (w ω τ j - w_star j) ^ 2 +
      2 * (1 - η τ j * lam j) * η τ j * ((w ω τ j - w_star j) * n ω j)) P := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hcross0, mul_zero, add_zero]

/-- Unrolled coordinate-wise MSE bound (`eq:proc_j`) for diagonal `H` under noise covariance
domination `σ² H - noiseCov ⪰ 0`, with `η 0 = 0` (`w ω 1 = w₁`). -/
theorem sgdCoordIterate_diagonal_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (η : ℕ → Fin d → ℝ) (hη0 : η 0 = fun _ ↦ 0) (w₁ : Fin d → ℝ) (σ : ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (t : ℕ)
    (hvar : ∀ τ < t + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ τ)).PosSemidef)
    (j : Fin d) :
    ∫ ω, (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ (t + 1) j - w_star j) ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 t, (1 - η i j * lam j) ^ 2) * (w₁ j - w_star j) ^ 2 +
        σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
          (∏ i ∈ Finset.Icc (k + 1) t, (1 - η i j * lam j) ^ 2) * (η k j) ^ 2 := by
  subst hH_diag
  induction t with
  | zero =>
    have hw1 (ω : Ω) : sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ 1 j = w₁ j := by
      simp [sgdCoordIterate_succ, sgdCoordIterate_zero, hη0]
    simp only [zero_add, hw1, integral_const, smul_eq_mul, probReal_univ, one_mul,
      show Finset.Icc 1 0 = ∅ from rfl, Finset.prod_empty, Finset.sum_empty, mul_zero, add_zero]
    exact le_rfl
  | succ t ih =>
    have hIH := ih (fun τ hτ ↦ hvar τ (Nat.lt_succ_of_lt hτ))
    have hstep := sgdCoordIterate_diagonal_step_eq P rfl hw H_samp b_samp η w₁
      hindep hHm hbm hHL2 hbL2 hH_mean hb_mean (t + 1) j
    have hdiag := (hvar (t + 1) (Nat.lt_succ_self (t + 1))).diag_nonneg (i := j)
    have hnoise_le : ∫ ω, (noiseVec (Matrix.diagonal lam) b (H_samp ω (t + 1)) (b_samp ω (t + 1))
        (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ (t + 1)) j) ^ 2 ∂P ≤ σ ^ 2 * lam j := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
        noiseCov_apply, sub_nonneg] at hdiag
      simpa [sq] using hdiag
    have hrec : ∫ ω, (sgdCoordIterate (H_samp ω) (b_samp ω) η w₁ (t + 2) j - w_star j) ^ 2 ∂P ≤
        (1 - η (t + 1) j * lam j) ^ 2 *
          ((∏ i ∈ Finset.Icc 1 t, (1 - η i j * lam j) ^ 2) * (w₁ j - w_star j) ^ 2 +
            σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
              (∏ i ∈ Finset.Icc (k + 1) t, (1 - η i j * lam j) ^ 2) * (η k j) ^ 2) +
          (η (t + 1) j) ^ 2 * (σ ^ 2 * lam j) := by
      rw [hstep]
      exact add_le_add (mul_le_mul_of_nonneg_left hIH (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hnoise_le (sq_nonneg _))
    refine hrec.trans_eq ?_
    have hIcc1 : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : t + 1 ∉ Finset.Icc 1 t := by simp
    have hsum1 : ∑ k ∈ Finset.Icc 1 (t + 1),
        (∏ i ∈ Finset.Icc (k + 1) (t + 1), (1 - η i j * lam j) ^ 2) * (η k j) ^ 2 =
        (∑ k ∈ Finset.Icc 1 t, (1 - η (t + 1) j * lam j) ^ 2 *
          ((∏ i ∈ Finset.Icc (k + 1) t, (1 - η i j * lam j) ^ 2) * (η k j) ^ 2)) +
          (η (t + 1) j) ^ 2 := by
      rw [hIcc1, Finset.sum_insert hnot1]
      have htop : Finset.Icc (t + 1 + 1) (t + 1) = ∅ := by ext m; simp
      rw [htop, Finset.prod_empty, one_mul, add_comm]
      refine congrArg (· + (η (t + 1) j) ^ 2) (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      have hIcck : Finset.Icc (k + 1) (t + 1) = insert (t + 1) (Finset.Icc (k + 1) t) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotk : t + 1 ∉ Finset.Icc (k + 1) t := by simp
      rw [hIcck, Finset.prod_insert hnotk, mul_assoc]
    rw [hsum1, hIcc1, Finset.prod_insert hnot1, ← Finset.mul_sum]
    ring

end CoordL2AndRecursion

/-! ### Coordinate-wise optimal schedule (`prop:sgd_opt_coord`, `eq:diag`, `eq:rate_coord`) -/

section CoordOptimal

/-- Coordinate-wise optimal learning rate schedule `η_{0,j} = 0` and
`η_{t,j} = 1 / (λ_j (t + 1))` for `t ≥ 1`. -/
noncomputable def coordOptSchedule {d : ℕ} (lam : Fin d → ℝ) (t : ℕ) (j : Fin d) : ℝ :=
  if t = 0 then 0 else 1 / (lam j * (t + 1 : ℕ))

theorem coordOptSchedule_def {d : ℕ} (lam : Fin d → ℝ) :
    coordOptSchedule lam = fun t j ↦ if t = 0 then 0 else 1 / (lam j * (t + 1 : ℕ)) := by
  rfl

@[simp]
theorem coordOptSchedule_zero {d : ℕ} (lam : Fin d → ℝ) (j : Fin d) :
    coordOptSchedule lam 0 j = 0 := by
  rfl

@[simp]
theorem coordOptSchedule_succ {d : ℕ} (lam : Fin d → ℝ) (t : ℕ) (j : Fin d) :
    coordOptSchedule lam (t + 1) j = 1 / (lam j * ((t : ℝ) + 1 + 1)) := by
  rw [coordOptSchedule_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  congr 2
  push_cast
  ring

private lemma integral_expectedQuadraticObj_diagonal_sub_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {lam b w_star : Fin d → ℝ}
    (hw : Matrix.diagonal lam *ᵥ w_star = b) {v : Ω → Fin d → ℝ}
    (hvL2 : ∀ j, MemLp (fun ω ↦ v ω j) 2 P) :
    2 * ∫ ω, (expectedQuadraticObj (Matrix.diagonal lam) b (v ω) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star) ∂P =
      ∑ j : Fin d, lam j * ∫ ω, (v ω j - w_star j) ^ 2 ∂P := by
  have hpoint (ω : Ω) : 2 * (expectedQuadraticObj (Matrix.diagonal lam) b (v ω) -
      expectedQuadraticObj (Matrix.diagonal lam) b w_star) =
      ∑ j : Fin d, lam j * (v ω j - w_star j) ^ 2 := by
    rw [expectedQuadraticObj_sub_eq (Matrix.isHermitian_diagonal lam) hw (v ω), quadForm_diagonal]
    simp only [Pi.sub_apply]
    ring
  have hint (j : Fin d) : Integrable (fun ω ↦ lam j * (v ω j - w_star j) ^ 2) P := by
    have hdiff : MemLp (fun ω ↦ v ω j - w_star j) 2 P := (hvL2 j).sub (memLp_const (w_star j))
    exact ((memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff).const_mul (lam j)
  rw [← integral_const_mul]
  simp_rw [hpoint]
  rw [integral_finset_sum' P Finset.univ _ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Excess risk identity for `coordOptSchedule` (`prop:sgd_opt_coord` leading equality). -/
theorem sgdCoord_optimal_excessRisk_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {lam b w_star : Fin d → ℝ}
    (hw : Matrix.diagonal lam *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (w₁ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) (t : ℕ) :
    2 * ∫ ω, (expectedQuadraticObj (Matrix.diagonal lam) b
        (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (t + 1)) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star) ∂P =
      ∑ j : Fin d, lam j * ∫ ω,
        (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P :=
  integral_expectedQuadraticObj_diagonal_sub_eq P hw fun j ↦
    sgdCoordIterate_memLp_two P H_samp b_samp (coordOptSchedule lam) w₁
      hindep hHm hbm hHL2 hbL2 (t + 1) j

private lemma coordOptSchedule_prod_eq {d : ℕ} {lam : Fin d → ℝ} {j : Fin d}
    (hlam : lam j ≠ 0) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t + 1) :
    ∏ i ∈ Finset.Icc m t, (1 - coordOptSchedule lam i j * lam j) ^ 2 =
      ((m : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ 2 := by
  induction t with
  | zero =>
    have hm1 : m = 1 := by omega
    subst hm1
    simp
  | succ t ih =>
    by_cases hm_top : m = t + 2
    · subst hm_top
      have hemp : Finset.Icc (t + 2) (t + 1) = ∅ := by ext k; simp
      rw [hemp, Finset.prod_empty, div_self (by positivity), one_pow]
    · have hmt' : m ≤ t + 1 := by omega
      have hIcc : Finset.Icc m (t + 1) = insert (t + 1) (Finset.Icc m t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : t + 1 ∉ Finset.Icc m t := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hmt']
      have hfac : 1 - coordOptSchedule lam (t + 1) j * lam j =
          ((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ) := by
        rw [coordOptSchedule_succ]
        have hden : ((t : ℝ) + 1 + 1) ≠ 0 := by positivity
        have hnum : ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 1 + 1 := by push_cast; ring
        have hnum1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        rw [hnum, hnum1]
        field_simp [hlam, hden]
        ring
      rw [hfac]
      have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have ht2 : ((t + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ht1, ht2]

/-- Coordinate-wise optimal schedule bound (`prop:sgd_opt_coord`, `eq:diag`). -/
theorem sgdCoord_optimal_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} (hlam : ∀ j, 0 < lam j)
    (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (w₁ : Fin d → ℝ) (σ : ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (t : ℕ)
    (hvar : ∀ τ < t + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ τ)).PosSemidef) :
    ∑ j : Fin d, lam j * ∫ ω,
        (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P ≤
      (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / ((t + 1 : ℕ) : ℝ) ^ 2 +
        ((t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) * (d : ℝ) * σ ^ 2 := by
  have hη0 : coordOptSchedule lam 0 = fun _ ↦ 0 := by
    funext j; exact coordOptSchedule_zero lam j
  have hcoord (j : Fin d) : lam j * ∫ ω,
      (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (t + 1) j -
        w_star j) ^ 2 ∂P ≤
      lam j * (w₁ j - w_star j) ^ 2 / ((t + 1 : ℕ) : ℝ) ^ 2 +
        ((t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) * σ ^ 2 := by
    have hdiag := mul_le_mul_of_nonneg_left
      (sgdCoordIterate_diagonal_le P hH_diag hw H_samp b_samp (coordOptSchedule lam) hη0 w₁ σ
        hindep hHm hbm hHL2 hbL2 hH_mean hb_mean t hvar j) (hlam j).le
    have hprod1 := coordOptSchedule_prod_eq (hlam j).ne' (le_refl 1) (Nat.le_add_left 1 t)
    have hsum : ∑ k ∈ Finset.Icc 1 t,
        (∏ i ∈ Finset.Icc (k + 1) t, (1 - coordOptSchedule lam i j * lam j) ^ 2) *
          (coordOptSchedule lam k j) ^ 2 =
        (t : ℝ) / (lam j ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) := by
      have hterm : ∀ k ∈ Finset.Icc 1 t,
          (∏ i ∈ Finset.Icc (k + 1) t, (1 - coordOptSchedule lam i j * lam j) ^ 2) *
            (coordOptSchedule lam k j) ^ 2 =
          1 / (lam j ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [coordOptSchedule_prod_eq (hlam j).ne' (by omega) (by omega)]
        have hk0 : k ≠ 0 := by omega
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have htpos : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsched : coordOptSchedule lam k j = 1 / (lam j * ((k + 1 : ℕ) : ℝ)) := by
          rw [coordOptSchedule_def]
          simp [hk0]
        rw [hsched]
        field_simp [(hlam j).ne', hkpos, htpos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show t + 1 - 1 = t by omega, nsmul_eq_mul]
      ring
    refine hdiag.trans_eq ?_
    rw [hprod1, hsum]
    have hlam_ne := (hlam j).ne'
    have htpos : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hlam_ne, htpos]
    ring
  calc ∑ j : Fin d, lam j * ∫ ω,
        (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P
      ≤ ∑ j : Fin d, (lam j * (w₁ j - w_star j) ^ 2 / ((t + 1 : ℕ) : ℝ) ^ 2 +
          ((t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) * σ ^ 2) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / ((t + 1 : ℕ) : ℝ) ^ 2 +
          ((t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) * (d : ℝ) * σ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Convergence rate `eq:rate_coord` for coordinate-wise optimal SGD (`1 ≤ T`). -/
theorem sgdCoord_optimal_rate {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} (hlam : ∀ j, 0 < lam j)
    (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (w₁ : Fin d → ℝ) (σ : ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (T : ℕ) (hT : 1 ≤ T)
    (hvar : ∀ τ < T + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ τ)).PosSemidef) :
    ∫ ω, (expectedQuadraticObj (Matrix.diagonal lam) b
        (sgdCoordIterate (H_samp ω) (b_samp ω) (coordOptSchedule lam) w₁ (T + 1)) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star) ∂P ≤
      (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / (2 * (T : ℝ) ^ 2) +
        (d : ℝ) * σ ^ 2 / (2 * (T : ℝ)) := by
  have heq := sgdCoord_optimal_excessRisk_eq P (hH_diag ▸ hw) H_samp b_samp w₁
    hindep hHm hbm hHL2 hbL2 T
  have hbd := sgdCoord_optimal_bound P hlam hH_diag hw H_samp b_samp w₁ σ
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean T hvar
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_le : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T
  have hTsq_le : (T : ℝ) ^ 2 ≤ ((T + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hT_pos.le hT_le 2
  have hbias_nonneg : 0 ≤ ∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _)
  have hbias : (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / ((T + 1 : ℕ) : ℝ) ^ 2 ≤
      (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / (T : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hbias_nonneg (sq_pos_of_pos hT_pos) hTsq_le
  have hvar_coef : (T : ℝ) / ((T + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
    calc (T : ℝ) / ((T + 1 : ℕ) : ℝ) ^ 2
        ≤ (T : ℝ) / (T : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hT_pos.le (sq_pos_of_pos hT_pos) hTsq_le
      _ = 1 / (T : ℝ) := by field_simp [hT_pos.ne']
  have hvar_bd : ((T : ℝ) / ((T + 1 : ℕ) : ℝ) ^ 2) * (d : ℝ) * σ ^ 2 ≤
      (d : ℝ) * σ ^ 2 / (T : ℝ) := by
    calc ((T : ℝ) / ((T + 1 : ℕ) : ℝ) ^ 2) * (d : ℝ) * σ ^ 2
        = ((T : ℝ) / ((T + 1 : ℕ) : ℝ) ^ 2) * ((d : ℝ) * σ ^ 2) := by ring
      _ ≤ (1 / (T : ℝ)) * ((d : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hvar_coef (by positivity)
      _ = (d : ℝ) * σ ^ 2 / (T : ℝ) := by ring
  have hhalf : 2 * ((∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / (2 * (T : ℝ) ^ 2) +
      (d : ℝ) * σ ^ 2 / (2 * (T : ℝ))) =
      (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) / (T : ℝ) ^ 2 +
        (d : ℝ) * σ ^ 2 / (T : ℝ) := by
    ring
  linarith

end CoordOptimal

/-! ### Inverse time schedule on diagonal Hessians (`prop:sgd_tinv`, `eq:rate_opt`) -/

section InverseTime

/-- Excess risk identity for `inverseTimeSchedule₁` (`prop:sgd_tinv` leading equality). -/
theorem sgdInverseTime_excessRisk_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {lam b w_star : Fin d → ℝ}
    (hw : Matrix.diagonal lam *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (L μ : ℝ) (w₁ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) (t : ℕ) :
    2 * ∫ ω, (expectedQuadraticObj (Matrix.diagonal lam) b
        (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1)) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star) ∂P =
      ∑ j : Fin d, lam j * ∫ ω,
        (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P :=
  integral_expectedQuadraticObj_diagonal_sub_eq P hw fun j ↦
    sgdIterate_memLp_two P H_samp b_samp (inverseTimeSchedule₁ L μ) w₁
      hindep hHm hbm hHL2 hbL2 (t + 1) j

private lemma one_sub_mul_le_rpow_of_le {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hr : 1 ≤ r) :
    1 - r * y ≤ (1 - y) ^ r := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ r - (1 - r * x)
  have hderiv : ∀ x ∈ Set.Icc 0 y,
      HasDerivAt g (r * (1 - x) ^ (r - 1) * (-1) - (-r)) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ r) (r * (1 - x) ^ (r - 1) * (-1)) x := by
      convert (((hasDerivAt_id' x).const_sub 1).rpow_const (p := r) (Or.inl hx1)) using 1
      ring
    have hd2 : HasDerivAt (fun t ↦ 1 - r * t) (-r) x := by
      simpa using ((hasDerivAt_id' x).const_mul r).const_sub 1
    exact hd1.sub hd2
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      exact ContinuousOn.rpow_const (f := fun x : ℝ ↦ 1 - x)
        (continuousOn_const.sub continuousOn_id) fun x hx ↦
          Or.inl (by linarith [hx.2])
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx_int
      have hx := interior_subset hx_int
      rw [(hderiv x hx).deriv]
      have hpow : (1 - x) ^ (r - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)
      have hr0 : 0 ≤ r := by linarith
      nlinarith
  have h0y := hmono (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma prod_Icc_div_telescope (f : ℕ → ℝ) {m₀ t : ℕ} (hm : m₀ ≤ t)
    (hf : ∀ k ∈ Finset.Icc m₀ t, f k ≠ 0) :
    ∏ i ∈ Finset.Icc (m₀ + 1) t, f (i - 1) / f i = f m₀ / f t := by
  induction t, hm using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (m₀ + 1) m₀ = ∅ := by ext i; simp
    rw [hemp, Finset.prod_empty, div_self (hf m₀ (Finset.left_mem_Icc.mpr le_rfl))]
  | succ k hk ih =>
    have hIcc : Finset.Icc (m₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (m₀ + 1) k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc (m₀ + 1) k := by simp
    have ih' := ih fun i hi ↦ hf i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩)
    rw [hIcc, Finset.prod_insert hnot, Nat.add_sub_cancel, ih']
    have hfk : f k ≠ 0 := hf k (Finset.mem_Icc.mpr ⟨hk, Nat.le_succ k⟩)
    field_simp [hfk]

private lemma sum_Ico_linear_add_rpow_le {L μ s : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hs : 2 ≤ s)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Ico 1 t, (L + μ * (k : ℝ)) ^ (s - 2) ≤
      (L + μ * (t : ℝ)) ^ (s - 1) / (μ * (s - 1)) := by
  let g : ℝ → ℝ := fun x ↦ (L + μ * x) ^ (s - 2)
  let G : ℝ → ℝ := fun x ↦ (μ * (s - 1))⁻¹ * (L + μ * x) ^ (s - 1)
  have hpos : ∀ x : ℝ, 1 ≤ x → 0 < L + μ * x := fun x hx ↦ by nlinarith
  have hg_mono : MonotoneOn g (Set.Icc ((1 : ℕ) : ℝ) (t : ℝ)) := by
    intro x hx y hy hxy
    simp only [Nat.cast_one] at hx
    exact Real.rpow_le_rpow (hpos x hx.1).le (by nlinarith) (by linarith)
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hs1 : 0 < s - 1 := by linarith
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (t : ℝ), HasDerivAt G (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le ht_real] at hx
    have hx_pos := hpos x hx.1
    have hlin : HasDerivAt (fun u : ℝ ↦ L + μ * u) μ x := by
      simpa using ((hasDerivAt_id x).const_mul μ).const_add L
    have hpow := (hlin.rpow_const (p := s - 1) (Or.inl hx_pos.ne')).const_mul (μ * (s - 1))⁻¹
    convert hpow using 1
    simp only [g, show s - 1 - 1 = s - 2 by ring]
    field_simp [hμ.ne', hs1.ne']
  have hcont : ContinuousOn g (Set.uIcc (1 : ℝ) (t : ℝ)) := by
    rw [Set.uIcc_of_le ht_real]
    refine ContinuousOn.rpow_const (f := fun x : ℝ ↦ L + μ * x)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro x hx; exact Or.inl (hpos x hx.1).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hbot_nonneg : 0 ≤ (L + μ * (1 : ℝ)) ^ (s - 1) :=
    Real.rpow_nonneg (hpos 1 le_rfl).le _
  have hint_le : ∑ k ∈ Finset.Ico 1 t, g (k : ℝ) ≤ ∫ x in ((1 : ℕ) : ℝ)..(t : ℝ), g x :=
    sum_Ico_le_integral_of_monotoneOn ht hg_mono
  rw [Nat.cast_one] at hint_le
  calc ∑ k ∈ Finset.Ico 1 t, (L + μ * (k : ℝ)) ^ (s - 2)
      = ∑ k ∈ Finset.Ico 1 t, g (k : ℝ) := rfl
    _ ≤ ∫ x in (1 : ℝ)..(t : ℝ), g x := hint_le
    _ = ((L + μ * (t : ℝ)) ^ (s - 1) - (L + μ * (1 : ℝ)) ^ (s - 1)) / (μ * (s - 1)) := by
        rw [hFTC]; simp only [G]; ring
    _ ≤ (L + μ * (t : ℝ)) ^ (s - 1) / (μ * (s - 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Inverse time decay bound (`prop:sgd_tinv`, `main.tex:448-465`) on diagonal Hessians. -/
theorem sgdInverseTime_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} {L μ : ℝ} (hμ : 0 < μ) (hlam : ∀ j, μ ≤ lam j ∧ lam j ≤ L)
    (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (w₁ : Fin d → ℝ) (σ : ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (t : ℕ)
    (hvar : ∀ τ < t + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ τ)).PosSemidef) :
    ∑ j : Fin d, lam j * ∫ ω,
        (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P ≤
      ((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) +
        ∑ j : Fin d, (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
          lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2) := by
  have hcoord (j : Fin d) : lam j * ∫ ω,
      (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1) j -
        w_star j) ^ 2 ∂P ≤
      ((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (lam j * (w₁ j - w_star j) ^ 2) +
        (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
          lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2) := by
    have hμj : μ ≤ lam j := (hlam j).1
    have hjL : lam j ≤ L := (hlam j).2
    have hj_pos : 0 < lam j := lt_of_lt_of_le hμ hμj
    have hL_pos : 0 < L := lt_of_lt_of_le hj_pos hjL
    have h2lam : 0 < 2 * lam j - μ := by linarith
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hw1 (ω : Ω) :
          sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ 1 j = w₁ j := by
        simp [sgdIterate_succ, sgdIterate_zero, inverseTimeSchedule₁_zero]
      simp only [zero_add, Nat.cast_zero, mul_zero, add_zero, hw1, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
      have hratio : 1 ≤ ((L + μ) / L) ^ 2 := by
        refine one_le_pow₀ ?_
        rw [one_le_div hL_pos]
        linarith
      have hbias : lam j * (w₁ j - w_star j) ^ 2 ≤
          ((L + μ) / L) ^ 2 * (lam j * (w₁ j - w_star j) ^ 2) := by
        simpa using mul_le_mul_of_nonneg_right hratio (mul_nonneg hj_pos.le (sq_nonneg _))
      have hnoise : 0 ≤ lam j ^ 2 / (2 * lam j - μ) * (1 / L) * σ ^ 2 +
          lam j ^ 2 * σ ^ 2 / L ^ 2 := by positivity
      linarith
    · let ηc : ℕ → Fin d → ℝ := fun s _ ↦ inverseTimeSchedule₁ L μ s
      have hη0 : ηc 0 = fun _ ↦ 0 := by funext _; exact inverseTimeSchedule₁_zero L μ
      have hw_eq (ω : Ω) (s : ℕ) :
          sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ s =
            sgdCoordIterate (H_samp ω) (b_samp ω) ηc w₁ s :=
        sgdIterate_eq_sgdCoordIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ s
      have hvar' : ∀ τ < t + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
          (fun ω ↦ b_samp ω τ)
          (fun ω ↦ sgdCoordIterate (H_samp ω) (b_samp ω) ηc w₁ τ)).PosSemidef :=
        fun τ hτ ↦ by simpa [hw_eq] using hvar τ hτ
      have hdiag := mul_le_mul_of_nonneg_left
        (sgdCoordIterate_diagonal_le P hH_diag hw H_samp b_samp ηc hη0 w₁ σ
          hindep hHm hbm hHL2 hbL2 hH_mean hb_mean t hvar' j) hj_pos.le
      simp_rw [← hw_eq] at hdiag
      let r : ℝ := lam j / μ
      let s : ℝ := 2 * r
      let f : ℕ → ℝ := fun k ↦ (L + μ * (k : ℝ)) ^ s
      have hr1 : 1 ≤ r := (one_le_div hμ).2 hμj
      have hs2 : 2 ≤ s := by linarith
      have hf_pos (k : ℕ) : 0 < f k := Real.rpow_pos_of_pos (by positivity) s
      have hstep_fac {i : ℕ} (hi : 1 ≤ i) :
          (1 - ηc i j * lam j) ^ 2 ≤ f (i - 1) / f i := by
        have hi0 : i ≠ 0 := by omega
        have hden_pos : 0 < L + μ * (i : ℝ) := by positivity
        have hsched : ηc i j = 1 / (L + μ * (i : ℝ)) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          simp only [ηc, inverseTimeSchedule₁_succ]
        let y : ℝ := μ / (L + μ * (i : ℝ))
        have hy0 : 0 ≤ y := by positivity
        have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        have hy1 : y < 1 := (div_lt_one hden_pos).2 (by nlinarith)
        have hry_nonneg : 0 ≤ 1 - r * y := by
          have hry_eq : r * y = lam j / (L + μ * (i : ℝ)) := by
            simp only [r, y]; field_simp [hμ.ne', hden_pos.ne']
          rw [hry_eq, sub_nonneg, div_le_one hden_pos]
          nlinarith
        have hbern := one_sub_mul_le_rpow_of_le hy0 hy1 hr1
        have h1y_eq : 1 - y = (L + μ * ((i - 1 : ℕ) : ℝ)) / (L + μ * (i : ℝ)) := by
          rw [Nat.cast_sub hi, Nat.cast_one]
          simp only [y]
          field_simp [hden_pos.ne']
          ring
        have hfac_eq : 1 - ηc i j * lam j = 1 - r * y := by
          rw [hsched]; simp only [r, y]; field_simp [hμ.ne', hden_pos.ne']
        have hsq : (1 - ηc i j * lam j) ^ 2 ≤ ((1 - y) ^ r) ^ 2 := by
          rw [hfac_eq]
          exact pow_le_pow_left₀ hry_nonneg hbern 2
        refine hsq.trans_eq ?_
        rw [← Real.rpow_natCast ((1 - y) ^ r) 2, ← Real.rpow_mul (by linarith),
          show r * (2 : ℕ) = s by simp only [s]; ring, h1y_eq,
          Real.div_rpow (by positivity) hden_pos.le]
      have hprod_le {m₀ : ℕ} (hm₀ : m₀ ≤ t) :
          ∏ i ∈ Finset.Icc (m₀ + 1) t, (1 - ηc i j * lam j) ^ 2 ≤ f m₀ / f t := by
        calc ∏ i ∈ Finset.Icc (m₀ + 1) t, (1 - ηc i j * lam j) ^ 2
            ≤ ∏ i ∈ Finset.Icc (m₀ + 1) t, f (i - 1) / f i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦
                hstep_fac (by have := (Finset.mem_Icc.mp hi).1; omega)
          _ = f m₀ / f t := prod_Icc_div_telescope f hm₀ fun k _ ↦ (hf_pos k).ne'
      have hbias : ∏ i ∈ Finset.Icc 1 t, (1 - ηc i j * lam j) ^ 2 ≤
          ((L + μ) / (L + μ * (t : ℝ))) ^ 2 := by
        have h0 := hprod_le (Nat.zero_le t)
        have hft_pos : 0 < L + μ * (t : ℝ) := by positivity
        have hrat_le : L / (L + μ * (t : ℝ)) ≤ (L + μ) / (L + μ * (t : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hft_pos.le
        have hrat1 : (L + μ) / (L + μ * (t : ℝ)) ≤ 1 :=
          (div_le_one hft_pos).2 (by nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht])
        calc ∏ i ∈ Finset.Icc 1 t, (1 - ηc i j * lam j) ^ 2
            ≤ f 0 / f t := h0
          _ = (L / (L + μ * (t : ℝ))) ^ s := by
              simp only [f, Nat.cast_zero, mul_zero, add_zero]
              rw [Real.div_rpow hL_pos.le hft_pos.le]
          _ ≤ ((L + μ) / (L + μ * (t : ℝ))) ^ s :=
              Real.rpow_le_rpow (by positivity) hrat_le (by linarith)
          _ ≤ ((L + μ) / (L + μ * (t : ℝ))) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hrat1 hs2
          _ = ((L + μ) / (L + μ * (t : ℝ))) ^ 2 := Real.rpow_two _
      have hIcc_split : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot_t : t ∉ Finset.Ico 1 t := by simp
      have htop_term :
          (∏ i ∈ Finset.Icc (t + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc t j) ^ 2 =
            1 / (L + μ * (t : ℝ)) ^ 2 := by
        have hemp : Finset.Icc (t + 1) t = ∅ := by ext i; simp
        have hsched_t : ηc t j = 1 / (L + μ * (t : ℝ)) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
          simp only [ηc, hm, inverseTimeSchedule₁_succ]
        rw [hemp, Finset.prod_empty, one_mul, hsched_t, div_pow, one_pow]
      have hIco_sum : ∑ k ∈ Finset.Ico 1 t,
          (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2 ≤
          1 / ((2 * lam j - μ) * (L + μ * (t : ℝ))) := by
        have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 t) :
            (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2 ≤
              (L + μ * (k : ℝ)) ^ (s - 2) / f t := by
          rw [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          have hk_pos : 0 < L + μ * (k : ℝ) := by positivity
          have hsched_k : (ηc k j) ^ 2 = ((L + μ * (k : ℝ)) ^ (2 : ℝ))⁻¹ := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp only [ηc, hm, inverseTimeSchedule₁_succ, Real.rpow_two, one_div, inv_pow]
          have hmle := mul_le_mul_of_nonneg_right (hprod_le hk.2.le) (sq_nonneg (ηc k j))
          refine hmle.trans_eq ?_
          rw [hsched_k, div_mul_eq_mul_div, ← Real.rpow_neg hk_pos.le,
            ← Real.rpow_add hk_pos, show s + -2 = s - 2 by ring]
        calc ∑ k ∈ Finset.Ico 1 t,
              (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2
            ≤ ∑ k ∈ Finset.Ico 1 t, (L + μ * (k : ℝ)) ^ (s - 2) / f t :=
              Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.Ico 1 t, (L + μ * (k : ℝ)) ^ (s - 2)) / f t :=
              (Finset.sum_div _ _ _).symm
          _ ≤ ((L + μ * (t : ℝ)) ^ (s - 1) / (μ * (s - 1))) / f t :=
              div_le_div_of_nonneg_right (sum_Ico_linear_add_rpow_le hL_pos hμ hs2 ht)
                (hf_pos t).le
          _ = 1 / ((2 * lam j - μ) * (L + μ * (t : ℝ))) := by
              have hft_pos : 0 < L + μ * (t : ℝ) := by positivity
              have hms : μ * (s - 1) = 2 * lam j - μ := by
                simp only [s, r]; field_simp [hμ.ne']
              rw [hms]
              have hdiv_rpow : (L + μ * (t : ℝ)) ^ (s - 1) / (L + μ * (t : ℝ)) ^ s =
                  (L + μ * (t : ℝ))⁻¹ := by
                rw [← Real.rpow_sub hft_pos, show s - 1 - s = -1 by ring, Real.rpow_neg_one]
              calc ((L + μ * (t : ℝ)) ^ (s - 1) / (2 * lam j - μ)) / f t
                  = ((L + μ * (t : ℝ)) ^ (s - 1) / (L + μ * (t : ℝ)) ^ s) / (2 * lam j - μ) := by
                    simp only [f]; ring
                _ = (L + μ * (t : ℝ))⁻¹ / (2 * lam j - μ) := by rw [hdiv_rpow]
                _ = 1 / ((2 * lam j - μ) * (L + μ * (t : ℝ))) := by
                    field_simp [h2lam.ne', hft_pos.ne']
      have hvar_sum : ∑ k ∈ Finset.Icc 1 t,
          (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2 ≤
          1 / ((2 * lam j - μ) * (L + μ * (t : ℝ))) + 1 / (L + μ * (t : ℝ)) ^ 2 := by
        rw [hIcc_split, Finset.sum_insert hnot_t, htop_term, add_comm]
        linarith
      have hbias_term : (∏ i ∈ Finset.Icc 1 t, (1 - ηc i j * lam j) ^ 2) *
          (lam j * (w₁ j - w_star j) ^ 2) ≤
          ((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (lam j * (w₁ j - w_star j) ^ 2) :=
        mul_le_mul_of_nonneg_right hbias (mul_nonneg hj_pos.le (sq_nonneg _))
      have hvar_term : lam j * (σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
          (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2) ≤
          lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
            lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2 := by
        have hcoef : 0 ≤ lam j ^ 2 * σ ^ 2 := by positivity
        have hden_ne : L + μ * (t : ℝ) ≠ 0 := by positivity
        calc lam j * (σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
              (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2)
            = (lam j ^ 2 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 t,
              (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2 := by ring
          _ ≤ (lam j ^ 2 * σ ^ 2) *
              (1 / ((2 * lam j - μ) * (L + μ * (t : ℝ))) + 1 / (L + μ * (t : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hvar_sum hcoef
          _ = lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
              lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2 := by
              field_simp [h2lam.ne', hden_ne]
      calc lam j * ∫ ω,
            (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1) j -
              w_star j) ^ 2 ∂P
          ≤ lam j * ((∏ i ∈ Finset.Icc 1 t, (1 - ηc i j * lam j) ^ 2) * (w₁ j - w_star j) ^ 2 +
              σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
                (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2) := hdiag
        _ = (∏ i ∈ Finset.Icc 1 t, (1 - ηc i j * lam j) ^ 2) * (lam j * (w₁ j - w_star j) ^ 2) +
              lam j * (σ ^ 2 * lam j * ∑ k ∈ Finset.Icc 1 t,
                (∏ i ∈ Finset.Icc (k + 1) t, (1 - ηc i j * lam j) ^ 2) * (ηc k j) ^ 2) := by ring
        _ ≤ ((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (lam j * (w₁ j - w_star j) ^ 2) +
              (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
                lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2) := add_le_add hbias_term hvar_term
  calc ∑ j : Fin d, lam j * ∫ ω,
        (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (t + 1) j -
          w_star j) ^ 2 ∂P
      ≤ ∑ j : Fin d, (((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (lam j * (w₁ j - w_star j) ^ 2) +
          (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
            lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ((L + μ) / (L + μ * (t : ℝ))) ^ 2 * (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) +
          ∑ j : Fin d, (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (t : ℝ))) * σ ^ 2 +
            lam j ^ 2 * σ ^ 2 / (L + μ * (t : ℝ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convergence rate `eq:rate_opt` for inverse time SGD on diagonal Hessians (`1 ≤ T`). -/
theorem sgdInverseTime_rate {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ}
    {lam b w_star : Fin d → ℝ} {L μ : ℝ} (hμ : 0 < μ) (hlam : ∀ j, μ ≤ lam j ∧ lam j ≤ L)
    (hH_diag : H = Matrix.diagonal lam) (hw : H *ᵥ w_star = b)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (w₁ : Fin d → ℝ) (σ : ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (T : ℕ) (hT : 1 ≤ T)
    (hvar : ∀ τ < T + 1, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ τ)).PosSemidef) :
    ∫ ω, (expectedQuadraticObj (Matrix.diagonal lam) b
        (sgdIterate (H_samp ω) (b_samp ω) (inverseTimeSchedule₁ L μ) w₁ (T + 1)) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star) ∂P ≤
      ((L + μ) ^ 2 / (2 * (L + μ * (T : ℝ)) ^ 2)) *
        (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) +
        (1 / (T : ℝ)) * ∑ j : Fin d, (lam j / μ) * σ ^ 2 := by
  have heq := sgdInverseTime_excessRisk_eq P (hH_diag ▸ hw) H_samp b_samp L μ w₁
    hindep hHm hbm hHL2 hbL2 T
  have hbd := sgdInverseTime_bound P hμ hlam hH_diag hw H_samp b_samp w₁ σ
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean T hvar
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hnoise_sum : ∑ j : Fin d, (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (T : ℝ))) * σ ^ 2 +
      lam j ^ 2 * σ ^ 2 / (L + μ * (T : ℝ)) ^ 2) ≤
      2 * ((1 / (T : ℝ)) * ∑ j : Fin d, (lam j / μ) * σ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hμj : μ ≤ lam j := (hlam j).1
    have hjL : lam j ≤ L := (hlam j).2
    have hj_pos : 0 < lam j := lt_of_lt_of_le hμ hμj
    have hL_pos : 0 < L := lt_of_lt_of_le hj_pos hjL
    have hden_pos : 0 < L + μ * (T : ℝ) := by positivity
    have hμT_le : μ * (T : ℝ) ≤ L + μ * (T : ℝ) := by linarith
    have h2lam_ge : lam j ≤ 2 * lam j - μ := by linarith
    have hpiece1 : lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (T : ℝ))) ≤
        lam j / (μ * (T : ℝ)) := by
      have h1 : lam j ^ 2 / (2 * lam j - μ) ≤ lam j := by
        rw [div_le_iff₀ (lt_of_lt_of_le hj_pos h2lam_ge)]
        nlinarith
      have h2 : 1 / (L + μ * (T : ℝ)) ≤ 1 / (μ * (T : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hμ hT_pos) hμT_le
      calc lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (T : ℝ)))
          ≤ lam j * (1 / (μ * (T : ℝ))) := mul_le_mul h1 h2 (by positivity) hj_pos.le
        _ = lam j / (μ * (T : ℝ)) := by ring
    have hpiece2 : lam j ^ 2 / (L + μ * (T : ℝ)) ^ 2 ≤ lam j / (μ * (T : ℝ)) := by
      have h1 : lam j / (L + μ * (T : ℝ)) ≤ 1 :=
        (div_le_one hden_pos).2 (by nlinarith)
      have h2 : 1 / (L + μ * (T : ℝ)) ≤ 1 / (μ * (T : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hμ hT_pos) hμT_le
      calc lam j ^ 2 / (L + μ * (T : ℝ)) ^ 2
          = lam j * (lam j / (L + μ * (T : ℝ))) * (1 / (L + μ * (T : ℝ))) := by
            field_simp [hden_pos.ne']
        _ ≤ lam j * 1 * (1 / (μ * (T : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hj_pos.le) h2 (by positivity)
              (by positivity)
        _ = lam j / (μ * (T : ℝ)) := by ring
    have hsum_j : (lam j ^ 2 / (2 * lam j - μ) * (1 / (L + μ * (T : ℝ))) +
        lam j ^ 2 / (L + μ * (T : ℝ)) ^ 2) * σ ^ 2 ≤ (2 * (lam j / (μ * (T : ℝ)))) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg σ)
    refine hsum_j.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · field_simp [hμ.ne', hT_pos.ne']
  have hbias_eq : ((L + μ) / (L + μ * (T : ℝ))) ^ 2 *
      (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2) =
      2 * (((L + μ) ^ 2 / (2 * (L + μ * (T : ℝ)) ^ 2)) *
        (∑ j : Fin d, lam j * (w₁ j - w_star j) ^ 2)) := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  linarith

end InverseTime

end Papers.arxiv_2110_14109
