module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.HalfLineTightness
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2112_09887.LindebergConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# C-Tightness and Feller Exponential Transition Limit for Critical CBP Step Processes

This module establishes the tightness, C-tightness, and subsequential Feller exponential
transition identity for the rescaled critical controlled branching process step processes
$W_{n+1}$ and $\mathcal{M}_{n+1}$ in $D([0, \infty), \mathbb{R})$
(`ProbabilityTheory.SkorokhodSpace ℝ`) from Section 3 of González, Martín-Chávez, and del Puerto
(`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248), under standard Lean axioms:

1. **Doob's $L^2$ maximal inequality and uniform sup-norm bounds**:
   `IsCriticalCBP.martingaleSum`, `IsCriticalCBP.martingale_martingaleSum`,
   `IsCriticalCBP.exists_uniform_bound_integral_sq_supNormAt_martingaleStepProcess`, and
   `IsCriticalCBP.exists_uniform_bound_integral_sq_supNormAt_rescaledStepProcess`.
2. **Aldous stopping condition and Skorokhod tightness**:
   `IsCriticalCBP.stepFiltration`, `IsCriticalCBP.isTightMeasureSet_martingaleStepProcess`, and
   `IsCriticalCBP.isTightMeasureSet_rescaledStepProcess`.
3. **Vanishing maximal jumps and C-tightness**:
   `IsCriticalCBP.ae_continuous_nonneg_zero_of_tendsto_rescaledStepProcess`.
4. **Feller exponential transition identity for subsequential limits**:
   `IsCriticalCBP.fellerPsi`, `IsCriticalCBP.fellerA`,
   `IsCriticalCBP.tendsto_feller_exp_transition_rescaledStepProcess`, and
   `IsCriticalCBP.subseq_limit_feller_exp_transition_rescaledStepProcess`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_09887

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-! ### 1. Discrete martingale, Doob $L^2$ maximal inequality, and uniform sup-norm bounds -/

/-- Discrete partial-sum martingale $S_m = \sum_{k=1}^m M_k$ associated with a critical CBP. -/
noncomputable def martingaleSum (hcrit : IsCriticalCBP cbp) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, hcrit.martingaleDiff k ω

/-- Definitional unfolding of `IsCriticalCBP.martingaleSum`. -/
lemma martingaleSum_def (hcrit : IsCriticalCBP cbp) (m : ℕ) (ω : Ω) :
    hcrit.martingaleSum m ω = ∑ k ∈ Finset.Icc 1 m, hcrit.martingaleDiff k ω := by
  rfl

/-- At `m = 0`, `hcrit.martingaleSum 0 ω = 0`. -/
@[simp]
lemma martingaleSum_zero (hcrit : IsCriticalCBP cbp) (ω : Ω) :
    hcrit.martingaleSum 0 ω = 0 := by
  simp [martingaleSum]

/-- Recurrence $S_{m+1} = S_m + M_{m+1}$ for `hcrit.martingaleSum`. -/
@[simp]
lemma martingaleSum_succ (hcrit : IsCriticalCBP cbp) (m : ℕ) (ω : Ω) :
    hcrit.martingaleSum (m + 1) ω =
      hcrit.martingaleSum m ω + hcrit.martingaleDiff (m + 1) ω := by
  simp only [martingaleSum]
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma measurable_martingaleDiff_natFiltration (hcrit : IsCriticalCBP cbp) (k : ℕ) :
    Measurable[cbp.natFiltration k] (hcrit.martingaleDiff k) := by
  have h1 : Measurable[cbp.natFiltration k] (cbp.genReal k) :=
    cbp.measurable_genReal_natFiltration k
  have h2 : Measurable[cbp.natFiltration k] (cbp.genReal (k - 1)) :=
    (cbp.measurable_genReal_natFiltration (k - 1)).mono (cbp.natFiltration.mono (Nat.sub_le k 1))
      le_rfl
  exact (h1.sub h2).sub measurable_const

/-- `hcrit.martingaleSum` is strongly adapted to `cbp.natFiltration`. -/
theorem adapted_martingaleSum (hcrit : IsCriticalCBP cbp) :
    StronglyAdapted cbp.natFiltration hcrit.martingaleSum := fun m ↦ by
  have hsum : StronglyMeasurable[cbp.natFiltration m]
      (∑ k ∈ Finset.Icc 1 m, hcrit.martingaleDiff k) :=
    Finset.stronglyMeasurable_sum (Finset.Icc 1 m) fun k hk ↦
      ((hcrit.measurable_martingaleDiff_natFiltration k).mono
        (cbp.natFiltration.mono (Finset.mem_Icc.mp hk).2) le_rfl).stronglyMeasurable
  convert hsum using 1
  ext ω; simp [martingaleSum]

/-- Square-integrability of `hcrit.martingaleSum m`. -/
theorem memLp_martingaleSum (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (m : ℕ) :
    MemLp (hcrit.martingaleSum m) 2 P :=
  memLp_finsetSum (Finset.Icc 1 m) fun k _ ↦ hcrit.memLp_martingaleDiff k

/-- `hcrit.martingaleSum` is a martingale with respect to `cbp.natFiltration` and `P`. -/
theorem martingale_martingaleSum (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    Martingale hcrit.martingaleSum cbp.natFiltration P := by
  refine martingale_nat hcrit.adapted_martingaleSum
    (fun m ↦ (hcrit.memLp_martingaleSum m).integrable one_le_two) fun m ↦ ?_
  have hfun : hcrit.martingaleSum (m + 1) =
      hcrit.martingaleSum m + hcrit.martingaleDiff (m + 1) := by
    ext ω; exact hcrit.martingaleSum_succ m ω
  rw [hfun]
  have hintS : Integrable (hcrit.martingaleSum m) P :=
    (hcrit.memLp_martingaleSum m).integrable one_le_two
  have hintM : Integrable (hcrit.martingaleDiff (m + 1)) P :=
    (hcrit.memLp_martingaleDiff (m + 1)).integrable one_le_two
  have hzero := hcrit.condExp_martingaleDiff_eq_zero (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hzero
  filter_upwards [condExp_add hintS hintM (cbp.natFiltration m),
    (condExp_of_stronglyMeasurable (cbp.natFiltration.le m)
      (hcrit.adapted_martingaleSum m) hintS).eventuallyEq, hzero] with ω hadd hS hM
  simp only [Pi.add_apply, Pi.zero_apply] at hadd hM ⊢
  rw [hadd, hS, hM, add_zero]

/-- Discrete optional-stopping $L^2$ orthogonality identity: for any family of predictable
indicator events `A k ∈ cbp.natFiltration (k - 1)`, the squared sum of `A k`-selected martingale
differences has expectation equal to the sum of the set integrals of `M_k^2` over `A k`. -/
private lemma integral_sq_sum_indicator_martingaleDiff (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ k, 1 ≤ k → MeasurableSet[cbp.natFiltration (k - 1)] (A k)) :
    ∀ N : ℕ,
      ∫ ω, (∑ k ∈ Finset.Icc 1 N, (A k).indicator (hcrit.martingaleDiff k) ω) ^ 2 ∂P =
        ∑ k ∈ Finset.Icc 1 N, ∫ ω in A k, (hcrit.martingaleDiff k ω) ^ 2 ∂P
  | 0 => by simp
  | N + 1 => by
      have ih := hcrit.integral_sq_sum_indicator_martingaleDiff A hA N
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      let Y : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (hcrit.martingaleDiff k)
      let U : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 N, Y k ω
      have hY_memLp : ∀ k, 1 ≤ k → MemLp (Y k) 2 P := fun k hk ↦
        (hcrit.memLp_martingaleDiff k).indicator
          (cbp.natFiltration.le (k - 1) _ (hA k hk)).nullMeasurableSet
      have hU_memLp : MemLp U 2 P :=
        memLp_finsetSum (Finset.Icc 1 N) fun k hk ↦ hY_memLp k (Finset.mem_Icc.mp hk).1
      have hU_meas : StronglyMeasurable[cbp.natFiltration N] U := by
        have hsum : StronglyMeasurable[cbp.natFiltration N] (∑ k ∈ Finset.Icc 1 N, Y k) := by
          refine Finset.stronglyMeasurable_sum (Finset.Icc 1 N) fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
          have hAk : MeasurableSet[cbp.natFiltration N] (A k) :=
            cbp.natFiltration.mono (by omega) _ (hA k hk1)
          have hMk : StronglyMeasurable[cbp.natFiltration N] (hcrit.martingaleDiff k) :=
            ((hcrit.measurable_martingaleDiff_natFiltration k).mono
              (cbp.natFiltration.mono hkN) le_rfl).stronglyMeasurable
          exact hMk.indicator hAk
        convert hsum using 1
        ext ω; simp [U]
      have hA_N : MeasurableSet[cbp.natFiltration N] (A (N + 1)) := by
        simpa only [Nat.add_sub_cancel] using hA (N + 1) (Nat.succ_pos N)
      let V : Ω → ℝ := (A (N + 1)).indicator U
      have hV_meas : StronglyMeasurable[cbp.natFiltration N] V := hU_meas.indicator hA_N
      have hV_memLp : MemLp V 2 P :=
        hU_memLp.indicator (cbp.natFiltration.le N _ hA_N).nullMeasurableSet
      have hcross_eq : ∀ ω, U ω * Y (N + 1) ω = (V * hcrit.martingaleDiff (N + 1)) ω := fun ω ↦ by
        dsimp only [V, Y, Pi.mul_apply]
        by_cases hω : ω ∈ A (N + 1) <;> simp [hω]
      have hcross_zero : ∫ ω, U ω * Y (N + 1) ω ∂P = 0 := by
        simp_rw [hcross_eq]
        have hprod_int : Integrable (V * hcrit.martingaleDiff (N + 1)) P :=
          hV_memLp.integrable_mul (hcrit.memLp_martingaleDiff (N + 1))
        rw [← integral_condExp (cbp.natFiltration.le N)]
        refine integral_eq_zero_of_ae ?_
        have hpull := condExp_mul_of_stronglyMeasurable_left hV_meas hprod_int
          ((hcrit.memLp_martingaleDiff (N + 1)).integrable one_le_two)
        have hzero := hcrit.condExp_martingaleDiff_eq_zero (N + 1) (Nat.succ_pos N)
        simp only [Nat.add_sub_cancel] at hzero
        filter_upwards [hpull, hzero] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
      have hYN1_memLp : MemLp (Y (N + 1)) 2 P := hY_memLp (N + 1) (Nat.succ_pos N)
      have hsq_exp : ∀ ω,
          (∑ k ∈ Finset.Icc 1 (N + 1), Y k ω) ^ 2 =
            ((U ω) ^ 2 + 2 * (U ω * Y (N + 1) ω)) + (Y (N + 1) ω) ^ 2 := fun ω ↦ by
        rw [hsplit, Finset.sum_insert (by simp)]; ring
      have hterm1 : Integrable (fun ω ↦ (U ω) ^ 2) P := hU_memLp.integrable_sq
      have hterm2 : Integrable (fun ω ↦ 2 * (U ω * Y (N + 1) ω)) P :=
        (hU_memLp.integrable_mul hYN1_memLp).const_mul 2
      have hterm12 : Integrable (fun ω ↦ (U ω) ^ 2 + 2 * (U ω * Y (N + 1) ω)) P :=
        hterm1.add hterm2
      have hterm3 : Integrable (fun ω ↦ (Y (N + 1) ω) ^ 2) P := hYN1_memLp.integrable_sq
      change ∫ ω, (∑ k ∈ Finset.Icc 1 (N + 1), Y k ω) ^ 2 ∂P = _
      simp_rw [hsq_exp]
      rw [integral_add hterm12 hterm3, integral_add hterm1 hterm2,
        integral_const_mul, hcross_zero, mul_zero, add_zero, ih]
      have hYsq : ∫ ω, (Y (N + 1) ω) ^ 2 ∂P =
          ∫ ω in A (N + 1), (hcrit.martingaleDiff (N + 1) ω) ^ 2 ∂P := by
        rw [← integral_indicator (cbp.natFiltration.le N _ hA_N)]
        congr 1; ext ω; dsimp only [Y]
        by_cases hω : ω ∈ A (N + 1) <;> simp [hω]
      rw [hYsq, hsplit, Finset.sum_insert (by simp), add_comm]

private lemma integral_sq_martingaleSum (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (N : ℕ) :
    ∫ ω, (hcrit.martingaleSum N ω) ^ 2 ∂P =
      ∑ k ∈ Finset.Icc 1 N, ∫ ω, (hcrit.martingaleDiff k ω) ^ 2 ∂P := by
  have h := hcrit.integral_sq_sum_indicator_martingaleDiff (fun _ ↦ Set.univ)
    (fun _ _ ↦ MeasurableSet.univ) N
  simpa only [Set.indicator_univ, Measure.restrict_univ, ← martingaleSum_def] using h

private lemma supNormAt_martingaleStepProcess_le (hcrit : IsCriticalCBP cbp)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) ≤
      (1 / ((n : ℝ) + 1)) * (cbp.genReal 0 ω +
        partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ ω) := by
  refine SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
  have hkt : ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ≤ ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))
  have hval : hcrit.martingaleStepProcess n ω t =
      (1 / ((n : ℝ) + 1)) *
        (cbp.genReal 0 ω + hcrit.martingaleSum ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω) := rfl
  rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |cbp.genReal 0 ω + hcrit.martingaleSum ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω|
      ≤ |cbp.genReal 0 ω| + |hcrit.martingaleSum ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω| := abs_add_le _ _
    _ = cbp.genReal 0 ω + ‖hcrit.martingaleSum ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω‖ := by
        rw [abs_of_nonneg (cbp.genReal_nonneg 0 ω), Real.norm_eq_abs]
    _ ≤ cbp.genReal 0 ω +
          partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ ω := by
        gcongr
        exact le_partialSups_of_le (f := fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) hkt ω

private lemma sq_supNormAt_martingaleStepProcess_le (hcrit : IsCriticalCBP cbp)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 ≤
      (2 / ((n : ℝ) + 1) ^ 2) * ((cbp.genReal 0 ω) ^ 2 +
        (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖)
          ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ ω) ^ 2) := by
  let a : ℝ := cbp.genReal 0 ω
  let b : ℝ := partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ ω
  let d : ℝ := (n : ℝ) + 1
  have h1 : SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) ≤ (1 / d) * (a + b) :=
    hcrit.supNormAt_martingaleStepProcess_le T n ω
  have h2 : 0 ≤ SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) :=
    SkorokhodSpace.supNormAt_nonneg T _
  have h3 : (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 ≤
      ((1 / d) * (a + b)) ^ 2 := pow_le_pow_left₀ h2 h1 2
  have h4 : ((1 / d) * (a + b)) ^ 2 ≤ (2 / d ^ 2) * (a ^ 2 + b ^ 2) := by
    have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    calc ((1 / d) * (a + b)) ^ 2 = (1 / d ^ 2) * (a + b) ^ 2 := by
          rw [mul_pow, one_div, inv_pow, ← one_div]
      _ ≤ (1 / d ^ 2) * (2 * (a ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 / d ^ 2) * (a ^ 2 + b ^ 2) := by ring
  exact h3.trans h4

private lemma memLp_partialSups_martingaleSum (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (N : ℕ) :
    MemLp (fun ω ↦ partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) 2 P := by
  have hbd : ∀ ω, ‖partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω‖ ≤
      ‖∑ k ∈ Finset.range (N + 1), ‖hcrit.martingaleSum k ω‖‖ := fun ω ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖hcrit.martingaleSum k ω‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hps_nn : 0 ≤ partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω :=
      (norm_nonneg (hcrit.martingaleSum 0 ω)).trans
        (le_partialSups_of_le (f := fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) (Nat.zero_le N) ω)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum_nn, abs_of_nonneg hps_nn]
    exact partialSups_le (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N
      (fun ω' ↦ ∑ k ∈ Finset.range (N + 1), ‖hcrit.martingaleSum k ω'‖)
      (fun k hk ω' ↦ Finset.single_le_sum (f := fun j ↦ ‖hcrit.martingaleSum j ω'‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) ω
  have hsum_memLp : MemLp (fun ω ↦ ∑ k ∈ Finset.range (N + 1), ‖hcrit.martingaleSum k ω‖) 2 P :=
    memLp_finsetSum (Finset.range (N + 1)) fun k _ ↦ (hcrit.memLp_martingaleSum k).norm
  have hps_meas : AEStronglyMeasurable
      (fun ω ↦ partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) P := by
    have heq : (fun ω ↦ partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) =
        (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          (fun k ω ↦ ‖hcrit.martingaleSum k ω‖) :=
      partialSups_eq_sup'_range (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N
    rw [heq]
    exact (Finset.measurable_sup' _ fun k _ ↦
      ((hcrit.adapted_martingaleSum k).mono
        (cbp.natFiltration.le k)).measurable.norm).aestronglyMeasurable
  exact hsum_memLp.mono hps_meas (Eventually.of_forall hbd)

private lemma integrable_sq_supNormAt_martingaleStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2) P := by
  let N : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2) P :=
    (((SkorokhodSpace.measurable_supNormAt T).comp
      (hcrit.measurable_martingaleStepProcess n)).pow_const 2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (2 / ((n : ℝ) + 1) ^ 2) *
      ((cbp.genReal 0 ω) ^ 2 +
        (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2)) P :=
    (((hcrit.memLp_genReal 0).integrable_sq).add
      (hcrit.memLp_partialSups_martingaleSum N).integrable_sq).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hcrit.sq_supNormAt_martingaleStepProcess_le T n ω

/-- Uniform $L^2$ maximal bound for the martingale step processes $\mathcal{M}_{n+1}$ on
$[0, T]$. -/
theorem exists_uniform_bound_integral_sq_supNormAt_martingaleStepProcess
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (T : ℝ≥0) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 ∂P ≤ C := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hMbd⟩ := hcrit.integral_martingaleDiff_sq_le
  let C : ℝ := 2 * (∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) + 8 * (T : ℝ) * (M₁ + M₂ * (T : ℝ))
  have hZ0_nn : 0 ≤ ∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  let N : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN_le : (N : ℝ) ≤ ((n : ℝ) + 1) * (T : ℝ) := Nat.floor_le (by positivity)
  have hdoob : ∫ ω, (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2 ∂P ≤
      4 * ∫ ω, ‖hcrit.martingaleSum N ω‖ ^ 2 ∂P :=
    hcrit.martingale_martingaleSum.integral_sq_partialSups_norm_le N (hcrit.memLp_martingaleSum N)
  have hSN_sq : ∫ ω, ‖hcrit.martingaleSum N ω‖ ^ 2 ∂P ≤ (N : ℝ) * (M₁ + M₂ * (N : ℝ)) := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hcrit.integral_sq_martingaleSum N]
    calc ∑ k ∈ Finset.Icc 1 N, ∫ ω, (hcrit.martingaleDiff k ω) ^ 2 ∂P
        ≤ ∑ k ∈ Finset.Icc 1 N, (M₁ + M₂ * ((k - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ hMbd k (Finset.mem_Icc.mp hk).1
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, (M₁ + M₂ * (N : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k - 1 ≤ N := (Nat.sub_le k 1).trans (Finset.mem_Icc.mp hk).2
          gcongr
      _ = (N : ℝ) * (M₁ + M₂ * (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hps_int : Integrable
      (fun ω ↦ (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2) P :=
    (hcrit.memLp_partialSups_martingaleSum N).integrable_sq
  have hdom : Integrable (fun ω ↦ (2 / ((n : ℝ) + 1) ^ 2) *
      ((cbp.genReal 0 ω) ^ 2 +
        (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2)) P :=
    (((hcrit.memLp_genReal 0).integrable_sq).add hps_int).const_mul _
  have h1 : (2 / ((n : ℝ) + 1) ^ 2) * (∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) ≤
      2 * (∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) := by
    have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hdiv2 : 2 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have h2 : (2 / ((n : ℝ) + 1) ^ 2) * (4 * ((N : ℝ) * (M₁ + M₂ * (N : ℝ)))) ≤
      8 * (T : ℝ) * (M₁ + M₂ * (T : ℝ)) := by
    have hdiv : (N : ℝ) / ((n : ℝ) + 1) ≤ (T : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hinv : M₁ / ((n : ℝ) + 1) ≤ M₁ := div_le_self hM₁ hn1
    have hrew : (2 / ((n : ℝ) + 1) ^ 2) * (4 * ((N : ℝ) * (M₁ + M₂ * (N : ℝ)))) =
        8 * ((N : ℝ) / ((n : ℝ) + 1)) * (M₁ / ((n : ℝ) + 1) +
          M₂ * ((N : ℝ) / ((n : ℝ) + 1))) := by
      field_simp; ring
    rw [hrew]
    have hnn1 : 0 ≤ (N : ℝ) / ((n : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ M₁ / ((n : ℝ) + 1) + M₂ * ((N : ℝ) / ((n : ℝ) + 1)) := by positivity
    have hle2 : M₁ / ((n : ℝ) + 1) + M₂ * ((N : ℝ) / ((n : ℝ) + 1)) ≤
        M₁ + M₂ * (T : ℝ) := by gcongr
    gcongr
  calc ∫ ω, (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 ∂P
      ≤ ∫ ω, (2 / ((n : ℝ) + 1) ^ 2) * ((cbp.genReal 0 ω) ^ 2 +
          (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2) ∂P :=
        integral_mono (hcrit.integrable_sq_supNormAt_martingaleStepProcess T n) hdom
          (hcrit.sq_supNormAt_martingaleStepProcess_le T n)
    _ = (2 / ((n : ℝ) + 1) ^ 2) * ((∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) +
          ∫ ω, (partialSups (fun k ω' ↦ ‖hcrit.martingaleSum k ω'‖) N ω) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add ((hcrit.memLp_genReal 0).integrable_sq) hps_int]
    _ ≤ (2 / ((n : ℝ) + 1) ^ 2) * ((∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) +
          4 * ((N : ℝ) * (M₁ + M₂ * (N : ℝ)))) := by
        gcongr; exact hdoob.trans (mul_le_mul_of_nonneg_left hSN_sq (by norm_num))
    _ = (2 / ((n : ℝ) + 1) ^ 2) * (∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P) +
          (2 / ((n : ℝ) + 1) ^ 2) * (4 * ((N : ℝ) * (M₁ + M₂ * (N : ℝ)))) := by ring
    _ ≤ C := by dsimp only [C]; linarith

private lemma supNormAt_rescaledStepProcess_le (hcrit : IsCriticalCBP cbp)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω) ≤
      SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) + (T : ℝ) * hcrit.α := by
  refine SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
  have hrel : cbp.rescaledStepProcess n ω t =
      hcrit.martingaleStepProcess n ω t +
        (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α := by
    rw [hcrit.martingaleStepProcess_apply_eq, cbp.rescaledStepProcess_apply]; ring
  rw [hrel, Real.norm_eq_abs]
  have hfl : (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) ≤ (T : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))
  have hα_nn : 0 ≤ hcrit.α := hcrit.α_pos.le
  have hdrift_nn : 0 ≤ (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α :=
    mul_nonneg (by positivity) hα_nn
  calc |hcrit.martingaleStepProcess n ω t +
        (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α|
      ≤ |hcrit.martingaleStepProcess n ω t| +
          |(⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α| := abs_add_le _ _
    _ = ‖hcrit.martingaleStepProcess n ω t‖ +
          (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α := by
        rw [Real.norm_eq_abs, abs_of_nonneg hdrift_nn]
    _ ≤ SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) + (T : ℝ) * hcrit.α := by
        gcongr
        exact SkorokhodSpace.norm_le_supNormAt ht _

private lemma integrable_sq_supNormAt_rescaledStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ (SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω)) ^ 2) P := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω)) ^ 2) P :=
    (((SkorokhodSpace.measurable_supNormAt T).comp
      (cbp.measurable_rescaledStepProcess n)).pow_const 2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦
      2 * (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 +
        2 * ((T : ℝ) * hcrit.α) ^ 2) P :=
    ((hcrit.integrable_sq_supNormAt_martingaleStepProcess T n).const_mul 2).add
      (integrable_const _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := hcrit.supNormAt_rescaledStepProcess_le T n ω
  have h2 := SkorokhodSpace.supNormAt_nonneg T (cbp.rescaledStepProcess n ω)
  nlinarith [sq_nonneg (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) -
    (T : ℝ) * hcrit.α)]

/-- Uniform $L^2$ maximal bound for the rescaled step processes $W_{n+1}$ on $[0, T]$. -/
theorem exists_uniform_bound_integral_sq_supNormAt_rescaledStepProcess
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (T : ℝ≥0) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, (SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω)) ^ 2 ∂P ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := hcrit.exists_uniform_bound_integral_sq_supNormAt_martingaleStepProcess T
  refine ⟨2 * C₀ + 2 * ((T : ℝ) * hcrit.α) ^ 2, by positivity, fun n ↦ ?_⟩
  have hdom : Integrable (fun ω ↦
      2 * (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 +
        2 * ((T : ℝ) * hcrit.α) ^ 2) P :=
    ((hcrit.integrable_sq_supNormAt_martingaleStepProcess T n).const_mul 2).add
      (integrable_const _)
  have hpt : ∀ ω, (SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω)) ^ 2 ≤
      2 * (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 +
        2 * ((T : ℝ) * hcrit.α) ^ 2 := fun ω ↦ by
    have h1 := hcrit.supNormAt_rescaledStepProcess_le T n ω
    have h2 := SkorokhodSpace.supNormAt_nonneg T (cbp.rescaledStepProcess n ω)
    nlinarith [sq_nonneg (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω) -
      (T : ℝ) * hcrit.α)]
  calc ∫ ω, (SkorokhodSpace.supNormAt T (cbp.rescaledStepProcess n ω)) ^ 2 ∂P
      ≤ ∫ ω, (2 * (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 +
          2 * ((T : ℝ) * hcrit.α) ^ 2) ∂P :=
        integral_mono (hcrit.integrable_sq_supNormAt_rescaledStepProcess T n) hdom hpt
    _ = 2 * (∫ ω, (SkorokhodSpace.supNormAt T (hcrit.martingaleStepProcess n ω)) ^ 2 ∂P) +
          2 * ((T : ℝ) * hcrit.α) ^ 2 := by
        rw [integral_add ((hcrit.integrable_sq_supNormAt_martingaleStepProcess T n).const_mul 2)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * C₀ + 2 * ((T : ℝ) * hcrit.α) ^ 2 := by linarith [hbd n]

/-! ### 2. Aldous stopping condition and Skorokhod tightness -/

/-- Rescaled continuous-time filtration $\mathcal{F}_{n+1}(t) = \mathcal{F}_{\lfloor(n+1)t\rfloor}$
for the step processes $W_{n+1}$ and $\mathcal{M}_{n+1}$. -/
noncomputable def stepFiltration (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Filtration ℝ≥0 mΩ where
  seq t := cbp.natFiltration ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊
  mono' _ _ hst := cbp.natFiltration.mono
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (by positivity)))
  le' _ := cbp.natFiltration.le _

/-- Pointwise evaluation of `stepFiltration`. -/
@[simp]
lemma stepFiltration_apply (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (t : ℝ≥0) :
    stepFiltration cbp n t = cbp.natFiltration ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ := by
  rfl

private lemma measurable_martingaleStepProcess_stepFiltration (hcrit : IsCriticalCBP cbp)
    (n : ℕ) (t : ℝ≥0) :
    Measurable[stepFiltration cbp n t] (fun ω ↦ hcrit.martingaleStepProcess n ω t) := by
  have heq : (fun ω ↦ hcrit.martingaleStepProcess n ω t) =
      fun ω ↦ (1 / ((n : ℝ) + 1)) * cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω -
        (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α :=
    funext fun ω ↦ hcrit.martingaleStepProcess_apply_eq n ω t
  rw [heq]
  exact (measurable_const.mul (cbp.measurable_genReal_natFiltration _)).sub measurable_const

private lemma measurable_rescaledStepProcess_stepFiltration (cbp : ControlledBranchingProcess Ω P)
    (n : ℕ) (t : ℝ≥0) :
    Measurable[stepFiltration cbp n t] (fun ω ↦ cbp.rescaledStepProcess n ω t) :=
  measurable_const.mul (cbp.measurable_genReal_natFiltration _)

private lemma floor_le_iff_lt_succ {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ⌊x⌋₊ ≤ m ↔ x < (m : ℝ) + 1 := by
  rw [← Nat.lt_succ_iff, Nat.floor_lt hx, Nat.cast_succ]

private lemma measurableSet_floor_stopping_le (cbp : ControlledBranchingProcess Ω P)
    (n : ℕ) {τ : Ω → ℝ≥0} (hτ : IsFiniteStoppingTimeOn (stepFiltration cbp n) τ)
    (h : ℝ≥0) (m : ℕ) :
    MeasurableSet[cbp.natFiltration m]
      {ω | ⌊((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ)⌋₊ ≤ m} := by
  classical
  let S : Finset ℝ≥0 := hτ.finite_range.toFinset.filter fun t ↦
    ((n : ℝ) + 1) * ((t + h : ℝ≥0) : ℝ) < (m : ℝ) + 1
  by_cases hS : S.Nonempty
  · let tmax : ℝ≥0 := S.max' hS
    have htmax_mem : tmax ∈ S := Finset.max'_mem S hS
    have htmax_lt : ((n : ℝ) + 1) * ((tmax + h : ℝ≥0) : ℝ) < (m : ℝ) + 1 :=
      (Finset.mem_filter.mp htmax_mem).2
    have hfl_le : ⌊((n : ℝ) + 1) * (tmax : ℝ)⌋₊ ≤ m := by
      rw [floor_le_iff_lt_succ (by positivity)]
      have hle : (tmax : ℝ) ≤ ((tmax + h : ℝ≥0) : ℝ) := by
        push_cast; linarith [NNReal.coe_nonneg h]
      nlinarith
    have hset_eq : {ω | ⌊((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ)⌋₊ ≤ m} =
        {ω | τ ω ≤ tmax} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [floor_le_iff_lt_succ (by positivity)]
      constructor
      · intro hlt
        exact Finset.le_max' S (τ ω) (Finset.mem_filter.mpr
          ⟨hτ.finite_range.mem_toFinset.mpr ⟨ω, rfl⟩, hlt⟩)
      · intro hle
        have hle' : ((τ ω + h : ℝ≥0) : ℝ) ≤ ((tmax + h : ℝ≥0) : ℝ) := by
          push_cast; gcongr
        nlinarith
    rw [hset_eq]
    exact cbp.natFiltration.mono hfl_le _ (hτ.measurableSet_le tmax)
  · have hset_eq : {ω | ⌊((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ)⌋₊ ≤ m} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [floor_le_iff_lt_succ (by positivity)]
      intro hlt
      exact hS ⟨τ ω, Finset.mem_filter.mpr
        ⟨hτ.finite_range.mem_toFinset.mpr ⟨ω, rfl⟩, hlt⟩⟩
    rw [hset_eq]
    exact @MeasurableSet.empty _ (cbp.natFiltration m)

private lemma exists_condVar_linear_bound (hcrit : IsCriticalCBP cbp) :
    ∃ (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ z : ℕ,
      cbp.offspringVar * cbp.controlMean z + cbp.offspringMean ^ 2 * cbp.controlVar z ≤
        C₀ + C₁ * (z : ℝ) := by
  obtain ⟨Cv, hCv, hCv_le⟩ := hcrit.exists_controlVar_le_linear
  let C₀ : ℝ := cbp.offspringVar * cbp.offspringMean⁻¹ * hcrit.α +
    cbp.offspringMean ^ 2 * cbp.controlVar 0
  let C₁ : ℝ := cbp.offspringVar * cbp.offspringMean⁻¹ + cbp.offspringMean ^ 2 * Cv
  have hm_pos := hcrit.offspringMean_pos
  have hσ_nn := cbp.offspringVar_nonneg
  have hα_nn := hcrit.α_pos.le
  have hν0_nn := cbp.controlVar_nonneg 0
  refine ⟨C₀, C₁, by positivity, by positivity, fun z ↦ ?_⟩
  rw [hcrit.controlMean_eq]
  have hcv : cbp.controlVar z ≤ cbp.controlVar 0 + Cv * (z : ℝ) := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp
    · linarith [hCv_le z hz, cbp.controlVar_nonneg 0]
  dsimp only [C₀, C₁]
  nlinarith [sq_nonneg cbp.offspringMean]

private lemma stopping_increment_l2_bound (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (τ : Ω → ℝ≥0),
      IsFiniteStoppingTimeOn (stepFiltration cbp n) τ →
      (∀ ω, τ ω ≤ (T : ℝ≥0) + 2) →
      ∀ (h : ℝ≥0), (h : ℝ) ≤ 1 →
        Integrable (fun ω ↦ (hcrit.martingaleStepProcess n ω (τ ω + h) -
          hcrit.martingaleStepProcess n ω (τ ω)) ^ 2) P ∧
        ∫ ω, (hcrit.martingaleStepProcess n ω (τ ω + h) -
          hcrit.martingaleStepProcess n ω (τ ω)) ^ 2 ∂P ≤
            ((h : ℝ) + 1 / ((n : ℝ) + 1)) * B := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hcv_bd⟩ := hcrit.exists_condVar_linear_bound
  obtain ⟨Csup, hCsup, hsup_bd⟩ :=
    hcrit.exists_uniform_bound_integral_sq_supNormAt_rescaledStepProcess ((T : ℝ≥0) + 3)
  let B : ℝ := C₀ + C₁ * (1 + Csup)
  refine ⟨B, by positivity, fun n τ hτ hτ_le h hh ↦ ?_⟩
  let N : ℕ := ⌊((n : ℝ) + 1) * (((T : ℝ≥0) + 3 : ℝ≥0) : ℝ)⌋₊
  let K₁ : Ω → ℕ := fun ω ↦ ⌊((n : ℝ) + 1) * (τ ω : ℝ)⌋₊
  let K₂ : Ω → ℕ := fun ω ↦ ⌊((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ)⌋₊
  have hK₁_le_K₂ : ∀ ω, K₁ ω ≤ K₂ ω := fun ω ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left
      (by push_cast; linarith [NNReal.coe_nonneg h]) (by positivity))
  have hK₂_le_N : ∀ ω, K₂ ω ≤ N := fun ω ↦ by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (τ ω : ℝ) ≤ ((T : ℝ≥0) + 2 : ℝ≥0) := NNReal.coe_le_coe.mpr (hτ_le ω)
    push_cast at h1 ⊢; linarith
  have hK_diff : ∀ ω, (K₂ ω - K₁ ω : ℕ) ≤ ⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ + 1 := fun ω ↦ by
    have h1 : (K₂ ω : ℝ) ≤ ((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ) :=
      Nat.floor_le (by positivity)
    rw [NNReal.coe_add] at h1
    have h2 : ((n : ℝ) + 1) * (τ ω : ℝ) < (K₁ ω : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((n : ℝ) + 1) * (h : ℝ) < (⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h4 : (K₂ ω : ℝ) < (K₁ ω : ℝ) + (⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ : ℝ) + 2 := by linarith
    have h5 : K₂ ω < K₁ ω + ⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ + 2 := by exact_mod_cast h4
    omega
  let A : ℕ → Set Ω := fun k ↦ {ω | K₁ ω < k ∧ k ≤ K₂ ω}
  have hA_meas : ∀ k, 1 ≤ k → MeasurableSet[cbp.natFiltration (k - 1)] (A k) := fun k hk ↦ by
    have heq : A k = {ω | K₁ ω ≤ k - 1} \ {ω | K₂ ω ≤ k - 1} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff]; omega
    rw [heq]
    have h1 : MeasurableSet[cbp.natFiltration (k - 1)] {ω | K₁ ω ≤ k - 1} := by
      simpa only [add_zero] using measurableSet_floor_stopping_le cbp n hτ 0 (k - 1)
    have h2 : MeasurableSet[cbp.natFiltration (k - 1)] {ω | K₂ ω ≤ k - 1} :=
      measurableSet_floor_stopping_le cbp n hτ h (k - 1)
    exact h1.diff h2
  have hstep_eq : ∀ ω, hcrit.martingaleStepProcess n ω (τ ω + h) -
      hcrit.martingaleStepProcess n ω (τ ω) =
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 N, (A k).indicator (hcrit.martingaleDiff k) ω := fun ω ↦ by
    change (1 / ((n : ℝ) + 1)) * (cbp.genReal 0 ω + hcrit.martingaleSum (K₂ ω) ω) -
      (1 / ((n : ℝ) + 1)) * (cbp.genReal 0 ω + hcrit.martingaleSum (K₁ ω) ω) = _
    rw [← mul_sub, add_sub_add_left_eq_sub]
    congr 1
    simp only [martingaleSum]
    have hsub : Finset.Icc 1 (K₁ ω) ⊆ Finset.Icc 1 (K₂ ω) :=
      Finset.Icc_subset_Icc_right (hK₁_le_K₂ ω)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hfil : ∑ k ∈ Finset.Icc 1 N, (A k).indicator (hcrit.martingaleDiff k) ω =
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k), hcrit.martingaleDiff k ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : ω ∈ A k <;> simp [hω]
    rw [hfil]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter, A, Set.mem_ofPred_eq]
    have h2 := hK₂_le_N ω
    omega
  have hint_sq : Integrable (fun ω ↦ (hcrit.martingaleStepProcess n ω (τ ω + h) -
      hcrit.martingaleStepProcess n ω (τ ω)) ^ 2) P := by
    have hmem : MemLp (fun ω ↦ (1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 N, (A k).indicator (hcrit.martingaleDiff k) ω) 2 P :=
      (memLp_finsetSum (Finset.Icc 1 N) fun k hk ↦
        (hcrit.memLp_martingaleDiff k).indicator
          (cbp.natFiltration.le (k -
            1) _ (hA_meas k (Finset.mem_Icc.mp hk).1)).nullMeasurableSet).const_mul _
    simpa only [← hstep_eq] using hmem.integrable_sq
  refine ⟨hint_sq, ?_⟩
  have hl2_id : ∫ ω, (hcrit.martingaleStepProcess n ω (τ ω + h) -
      hcrit.martingaleStepProcess n ω (τ ω)) ^ 2 ∂P =
        (1 / ((n : ℝ) + 1) ^ 2) *
          ∑ k ∈ Finset.Icc 1 N, ∫ ω in A k, (hcrit.martingaleDiff k ω) ^ 2 ∂P := by
    simp_rw [hstep_eq, mul_pow, one_div, inv_pow, ← one_div]
    rw [integral_const_mul, hcrit.integral_sq_sum_indicator_martingaleDiff A hA_meas N]
  rw [hl2_id]
  let Ssup : Ω → ℝ := fun ω ↦ SkorokhodSpace.supNormAt ((T : ℝ≥0) + 3) (cbp.rescaledStepProcess n ω)
  have hSsup_nn : ∀ ω, 0 ≤ Ssup ω := fun ω ↦ SkorokhodSpace.supNormAt_nonneg _ _
  have hSsup_int : Integrable Ssup P := by
    have hmeas : AEStronglyMeasurable Ssup P :=
      ((SkorokhodSpace.measurable_supNormAt _).comp
        (cbp.measurable_rescaledStepProcess n)).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 1 + (Ssup ω) ^ 2) P :=
      (integrable_const 1).add (hcrit.integrable_sq_supNormAt_rescaledStepProcess _ n)
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hSsup_nn ω)]
    nlinarith [sq_nonneg (Ssup ω - 1)]
  have hSsup_int_le : ∫ ω, Ssup ω ∂P ≤ 1 + Csup := by
    calc ∫ ω, Ssup ω ∂P
        ≤ ∫ ω, (1 + (Ssup ω) ^ 2) ∂P :=
          integral_mono hSsup_int
            ((integrable_const 1).add (hcrit.integrable_sq_supNormAt_rescaledStepProcess _ n))
            fun ω ↦ by nlinarith [sq_nonneg (Ssup ω - 1)]
      _ = 1 + ∫ ω, (Ssup ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const 1)
            (hcrit.integrable_sq_supNormAt_rescaledStepProcess _ n),
            integral_const, probReal_univ, one_smul]
      _ ≤ 1 + Csup := by linarith [hsup_bd n]
  have hterm_le : ∀ k ∈ Finset.Icc 1 N,
      ∫ ω in A k, (hcrit.martingaleDiff k ω) ^ 2 ∂P ≤
        ∫ ω, (A k).indicator (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') ω ∂P := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hAk_mΩ : MeasurableSet (A k) := cbp.natFiltration.le (k - 1) _ (hA_meas k hk1)
    rw [← setIntegral_condExp (cbp.natFiltration.le (k - 1))
      (hcrit.memLp_martingaleDiff k).integrable_sq (hA_meas k hk1)]
    have hae_eq : ∫ ω in A k,
        P[fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 | cbp.natFiltration (k - 1)] ω ∂P =
        ∫ ω in A k, (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) ∂P :=
      setIntegral_congr_ae hAk_mΩ
        ((hcrit.condExp_martingaleDiff_sq_eq k hk1).mono fun ω hω _ ↦ hω)
    rw [hae_eq, integral_indicator hAk_mΩ]
    have hdom_int : IntegrableOn (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') (A k) P :=
      ((integrable_const C₀).add (hSsup_int.const_mul _)).integrableOn
    have hlhs_int : IntegrableOn (fun ω ↦
        cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) (A k) P :=
      integrable_condExp.integrableOn.congr_fun_ae
        (ae_restrict_of_ae (hcrit.condExp_martingaleDiff_sq_eq k hk1))
    refine setIntegral_mono_on hlhs_int hdom_int hAk_mΩ fun ω _ ↦ ?_
    have hgen_le : cbp.genReal (k - 1) ω ≤ ((n : ℝ) + 1) * Ssup ω := by
      let tk : ℝ≥0 := ⟨((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1), by positivity⟩
      have htk_le : tk ≤ (T : ℝ≥0) + 3 := by
        rw [← NNReal.coe_le_coe]
        change ((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ (((T : ℝ≥0) + 3 : ℝ≥0) : ℝ)
        rw [div_le_iff₀ (by positivity), mul_comm]
        have hk1N : ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le k 1).trans hkN
        exact hk1N.trans (Nat.floor_le (by positivity))
      have hfl_tk : ⌊((n : ℝ) + 1) * (tk : ℝ)⌋₊ = k - 1 := by
        have hmul : ((n : ℝ) + 1) * (tk : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          change ((n : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) = _
          field_simp
        rw [hmul, Nat.floor_natCast]
      have hnorm : ‖cbp.rescaledStepProcess n ω tk‖ ≤ Ssup ω :=
        SkorokhodSpace.norm_le_supNormAt htk_le _
      rw [Real.norm_eq_abs, abs_of_nonneg (cbp.rescaledStepProcess_nonneg n ω tk),
        cbp.rescaledStepProcess_apply, hfl_tk] at hnorm
      have h1 : (1 / ((n : ℝ) + 1)) * cbp.genReal (k - 1) ω ≤ Ssup ω := hnorm
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
      linarith
    have hbd := hcv_bd (cbp.gen (k - 1) ω)
    change _ ≤ C₀ + C₁ * cbp.genReal (k - 1) ω at hbd
    nlinarith
  have hsum_int : ∀ k ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ (A k).indicator (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') ω) P :=
    fun k hk ↦ ((integrable_const C₀).add (hSsup_int.const_mul _)).indicator
      (cbp.natFiltration.le (k - 1) _ (hA_meas k (Finset.mem_Icc.mp hk).1))
  have hsum_bd : ∑ k ∈ Finset.Icc 1 N, ∫ ω in A k, (hcrit.martingaleDiff k ω) ^ 2 ∂P ≤
      ∫ ω, (((n : ℝ) + 1) * (h : ℝ) + 1) * (C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω) ∂P := by
    calc ∑ k ∈ Finset.Icc 1 N, ∫ ω in A k, (hcrit.martingaleDiff k ω) ^ 2 ∂P
        ≤ ∑ k ∈ Finset.Icc 1 N,
            ∫ ω, (A k).indicator (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') ω ∂P :=
          Finset.sum_le_sum hterm_le
      _ = ∫ ω, ∑ k ∈ Finset.Icc 1 N,
            (A k).indicator (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') ω ∂P :=
          (integral_finsetSum _ hsum_int).symm
      _ ≤ ∫ ω, (((n : ℝ) + 1) * (h : ℝ) + 1) * (C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω) ∂P := by
          refine integral_mono (integrable_finsetSum _ hsum_int)
            (((integrable_const C₀).add (hSsup_int.const_mul _)).const_mul _) fun ω ↦ ?_
          have hrew : ∑ k ∈ Finset.Icc 1 N,
              (A k).indicator (fun ω' ↦ C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω') ω =
              (((Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k)).card : ℝ) *
                (C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω) := by
            rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hrew]
          have hcard : ((Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k)).card ≤
              ⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ + 1 := by
            have hsub : (Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k) =
                Finset.Ioc (K₁ ω) (K₂ ω) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, A,
                Set.mem_ofPred_eq]
              have h2 := hK₂_le_N ω
              omega
            rw [hsub, Nat.card_Ioc]
            exact hK_diff ω
          have hcardR : (((Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k)).card : ℝ) ≤
              ((n : ℝ) + 1) * (h : ℝ) + 1 := by
            have h1 : (((Finset.Icc 1 N).filter (fun k ↦ ω ∈ A k)).card : ℝ) ≤
                (⌊((n : ℝ) + 1) * (h : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
            linarith [Nat.floor_le (a := ((n : ℝ) + 1) * (h : ℝ)) (by positivity)]
          exact mul_le_mul_of_nonneg_right hcardR (by have := hSsup_nn ω; positivity)
  have hmul_eval : (1 / ((n : ℝ) + 1) ^ 2) *
      ∫ ω, (((n : ℝ) + 1) * (h : ℝ) + 1) * (C₀ + C₁ * ((n : ℝ) + 1) * Ssup ω) ∂P ≤
      ((h : ℝ) + 1 / ((n : ℝ) + 1)) * B := by
    rw [integral_const_mul,
      integral_add (integrable_const C₀) (hSsup_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrew : (1 / ((n : ℝ) + 1) ^ 2) *
        ((((n : ℝ) + 1) * (h : ℝ) + 1) * (C₀ + C₁ * ((n : ℝ) + 1) * ∫ ω, Ssup ω ∂P)) =
        ((h : ℝ) + 1 / ((n : ℝ) + 1)) * (C₀ / ((n : ℝ) + 1) + C₁ * ∫ ω, Ssup ω ∂P) := by
      field_simp
    rw [hrew]
    have hle1 : C₀ / ((n : ℝ) + 1) ≤ C₀ := div_le_self hC₀ hn1
    have hle2 : C₁ * ∫ ω, Ssup ω ∂P ≤ C₁ * (1 + Csup) :=
      mul_le_mul_of_nonneg_left hSsup_int_le hC₁
    exact mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans hmul_eval

private lemma measureReal_ge_le_div_sq_integral {f : Ω → ℝ} [IsProbabilityMeasure P]
    (hf_int : Integrable (fun ω ↦ (f ω) ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |f ω|} ≤ (1 / ε ^ 2) * ∫ ω, (f ω) ^ 2 ∂P := by
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ε ^ 2 ≤ (f ω) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (f ω)]
    exact pow_le_pow_left₀ hε.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sq_nonneg (f ω)) hf_int (ε ^ 2)
  have h1 : P.real {ω | ε ≤ |f ω|} ≤ P.real {ω | ε ^ 2 ≤ (f ω) ^ 2} :=
    measureReal_mono hsub
  have h2 : ε ^ 2 * P.real {ω | ε ^ 2 ≤ (f ω) ^ 2} ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    simpa only [Measure.real_def] using hmarkov
  have h3 : P.real {ω | ε ^ 2 ≤ (f ω) ^ 2} ≤ (1 / ε ^ 2) * ∫ ω, (f ω) ^ 2 ∂P := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε)]
    linarith
  exact h1.trans h3

private lemma sup_tight_of_uniform_l2_bound [IsProbabilityMeasure P]
    {X : ℕ → Ω → SkorokhodSpace ℝ}
    (hint : ∀ (T : ℕ) (n : ℕ),
      Integrable (fun ω ↦ (SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)) ^ 2) P)
    (hbd : ∀ (T : ℕ), ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, (SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)) ^ 2 ∂P ≤ C) :
    ∀ (T : ℕ) (η : ℝ), 0 < η → ∃ K : ℝ, 0 ≤ K ∧
      ∀ n, P.real {ω | K < SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)} < η := by
  intro T η hη
  obtain ⟨C, hC, hCbd⟩ := hbd T
  let K : ℝ := max 1 ((C + 1) / η)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : (C + 1) / η ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  refine ⟨K, hK_pos.le, fun n ↦ ?_⟩
  have hsub : {ω | K < SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)} ⊆
      {ω | K ≤ |SkorokhodSpace.supNormAt (T : ℝ≥0) (X n ω)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le.trans (le_abs_self _)
  have h1 := (measureReal_mono hsub).trans (measureReal_ge_le_div_sq_integral (hint T n) hK_pos)
  have hKsq : (C + 1) / η ≤ K ^ 2 := by nlinarith
  have h2 : (1 / K ^ 2) * C < η := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos hK_pos)]
    have h3 : C + 1 ≤ K ^ 2 * η := (div_le_iff₀ hη).mp hKsq
    linarith [mul_comm (K ^ 2) η]
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left (hCbd n) (by positivity)).trans_lt h2)

/-- **Skorokhod tightness of the martingale step processes $\mathcal{M}_{n+1}$** in
$D([0, \infty), \mathbb{R})$ (`SkorokhodSpace ℝ`), proved via the half-line Aldous criterion. -/
theorem isTightMeasureSet_martingaleStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] :
    IsTightMeasureSet (Set.range fun n ↦ P.map (hcrit.martingaleStepProcess n)) := by
  refine isTightMeasureSet_skorokhodSpace_of_aldous
    (ℱ := fun n ↦ stepFiltration cbp n)
    (fun n ↦ hcrit.measurable_martingaleStepProcess n)
    (fun n t ↦ hcrit.measurable_martingaleStepProcess_stepFiltration n t)
    (sup_tight_of_uniform_l2_bound
      (fun T n ↦ hcrit.integrable_sq_supNormAt_martingaleStepProcess (T : ℝ≥0) n)
      (fun T ↦ hcrit.exists_uniform_bound_integral_sq_supNormAt_martingaleStepProcess (T : ℝ≥0)))
    fun T ε hε η hη ↦ ?_
  obtain ⟨B, hB, hBbd⟩ := hcrit.stopping_increment_l2_bound T
  let δ : ℝ := min 1 (η * ε ^ 2 / (2 * (B + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ η * ε ^ 2 / (2 * (B + 1)) := min_le_right _ _
  let N : ℕ := ⌈1 / δ⌉₊
  refine ⟨δ, hδ_pos, N, fun n hn τ hτ hτ_le h hh ↦ ?_⟩
  have hn_inv : 1 / ((n : ℝ) + 1) ≤ δ := by
    have h1 : 1 / δ ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    nlinarith
  obtain ⟨hint, hbd⟩ := hBbd n τ hτ hτ_le h (hh.trans hδ1)
  have hmarkov := measureReal_ge_le_div_sq_integral hint hε
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans ?_)
  have hsum_le : (h : ℝ) + 1 / ((n : ℝ) + 1) ≤ 2 * δ := by linarith
  have h2δ : 2 * δ ≤ η * ε ^ 2 / (B + 1) := by
    calc 2 * δ ≤ 2 * (η * ε ^ 2 / (2 * (B + 1))) := by linarith
      _ = η * ε ^ 2 / (B + 1) := by field_simp
  have hstep : (1 / ε ^ 2) * (((h : ℝ) + 1 / ((n : ℝ) + 1)) * B) ≤
      (1 / ε ^ 2) * ((η * ε ^ 2 / (B + 1)) * B) := by gcongr; linarith
  refine hstep.trans ?_
  have heq : (1 / ε ^ 2) * ((η * ε ^ 2 / (B + 1)) * B) = η * (B / (B + 1)) := by
    field_simp
  rw [heq]
  have hBdiv : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  nlinarith

/-- **Skorokhod tightness of the rescaled step processes $W_{n+1}$** in
$D([0, \infty), \mathbb{R})$ (`SkorokhodSpace ℝ`), proved via the half-line Aldous criterion. -/
theorem isTightMeasureSet_rescaledStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] :
    IsTightMeasureSet (Set.range fun n ↦ P.map (cbp.rescaledStepProcess n)) := by
  refine isTightMeasureSet_skorokhodSpace_of_aldous
    (ℱ := fun n ↦ stepFiltration cbp n)
    (fun n ↦ cbp.measurable_rescaledStepProcess n)
    (fun n t ↦ measurable_rescaledStepProcess_stepFiltration cbp n t)
    (sup_tight_of_uniform_l2_bound
      (fun T n ↦ hcrit.integrable_sq_supNormAt_rescaledStepProcess (T : ℝ≥0) n)
      (fun T ↦ hcrit.exists_uniform_bound_integral_sq_supNormAt_rescaledStepProcess (T : ℝ≥0)))
    fun T ε hε η hη ↦ ?_
  obtain ⟨B, hB, hBbd⟩ := hcrit.stopping_increment_l2_bound T
  have hα_pos := hcrit.α_pos
  let δ : ℝ := min 1 (min (ε / (4 * hcrit.α)) (η * (ε / 2) ^ 2 / (2 * (B + 1))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_drift : δ ≤ ε / (4 * hcrit.α) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_l2 : δ ≤ η * (ε / 2) ^ 2 / (2 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let N : ℕ := ⌈1 / δ⌉₊
  refine ⟨δ, hδ_pos, N, fun n hn τ hτ hτ_le h hh ↦ ?_⟩
  have hn_inv : 1 / ((n : ℝ) + 1) ≤ δ := by
    have h1 : 1 / δ ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    nlinarith
  have hsub : {ω | ε ≤ |cbp.rescaledStepProcess n ω (τ ω + h) -
      cbp.rescaledStepProcess n ω (τ ω)|} ⊆
      {ω | ε / 2 ≤ |hcrit.martingaleStepProcess n ω (τ ω + h) -
        hcrit.martingaleStepProcess n ω (τ ω)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let K₁ : ℕ := ⌊((n : ℝ) + 1) * (τ ω : ℝ)⌋₊
    let K₂ : ℕ := ⌊((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ)⌋₊
    have hrel : cbp.rescaledStepProcess n ω (τ ω + h) - cbp.rescaledStepProcess n ω (τ ω) =
        (hcrit.martingaleStepProcess n ω (τ ω + h) - hcrit.martingaleStepProcess n ω (τ ω)) +
          (((K₂ : ℝ) - (K₁ : ℝ)) / ((n : ℝ) + 1)) * hcrit.α := by
      rw [hcrit.martingaleStepProcess_apply_eq, hcrit.martingaleStepProcess_apply_eq,
        cbp.rescaledStepProcess_apply, cbp.rescaledStepProcess_apply]
      dsimp only [K₁, K₂]; ring
    have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := by
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left
        (by push_cast; linarith [NNReal.coe_nonneg h]) (by positivity))
    have hK_diff : (K₂ : ℝ) - (K₁ : ℝ) ≤ ((n : ℝ) + 1) * (h : ℝ) + 1 := by
      have h1 : (K₂ : ℝ) ≤ ((n : ℝ) + 1) * ((τ ω + h : ℝ≥0) : ℝ) := Nat.floor_le (by positivity)
      rw [NNReal.coe_add] at h1
      have h2 : ((n : ℝ) + 1) * (τ ω : ℝ) < (K₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hdrift_le : |(((K₂ : ℝ) - (K₁ : ℝ)) / ((n : ℝ) + 1)) * hcrit.α| ≤ ε / 2 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) hα_pos.le)]
      have h1 : ((K₂ : ℝ) - (K₁ : ℝ)) / ((n : ℝ) + 1) ≤ (h : ℝ) + 1 / ((n : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : ((h : ℝ) + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
            ((n : ℝ) + 1) * (h : ℝ) + 1 := by field_simp
        linarith
      have h2 : ((h : ℝ) + 1 / ((n : ℝ) + 1)) * hcrit.α ≤ 2 * δ * hcrit.α := by nlinarith
      have h3 : 2 * δ * hcrit.α ≤ ε / 2 := by
        have h4 : δ * (4 * hcrit.α) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ_drift
        linarith
      nlinarith
    rw [hrel] at hω
    linarith [abs_add_le
      (hcrit.martingaleStepProcess n ω (τ ω + h) - hcrit.martingaleStepProcess n ω (τ ω))
      ((((K₂ : ℝ) - (K₁ : ℝ)) / ((n : ℝ) + 1)) * hcrit.α)]
  refine (measureReal_mono hsub).trans ?_
  obtain ⟨hint, hbd⟩ := hBbd n τ hτ hτ_le h (hh.trans hδ1)
  have hmarkov := measureReal_ge_le_div_sq_integral hint (half_pos hε)
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans ?_)
  have hsum_le : (h : ℝ) + 1 / ((n : ℝ) + 1) ≤ 2 * δ := by linarith
  have h2δ : 2 * δ ≤ η * (ε / 2) ^ 2 / (B + 1) := by
    calc 2 * δ ≤ 2 * (η * (ε / 2) ^ 2 / (2 * (B + 1))) := by linarith
      _ = η * (ε / 2) ^ 2 / (B + 1) := by field_simp
  have hstep : (1 / (ε / 2) ^ 2) * (((h : ℝ) + 1 / ((n : ℝ) + 1)) * B) ≤
      (1 / (ε / 2) ^ 2) * ((η * (ε / 2) ^ 2 / (B + 1)) * B) := by gcongr; linarith
  refine hstep.trans ?_
  have heq : (1 / (ε / 2) ^ 2) * ((η * (ε / 2) ^ 2 / (B + 1)) * B) = η * (B / (B + 1)) := by
    field_simp
  rw [heq]
  have hBdiv : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  nlinarith

/-! ### 3. Vanishing maximal jumps and C-tightness -/

private lemma exists_step_jump_of_jump {a : ℕ → ℝ} {n : ℕ} {T : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧
        ε < |a ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ - a ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊|) :
    ∃ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊, ε < |a k - a (k - 1)| := by
  obtain ⟨t, htT, ht⟩ := h
  let k : ℕ := ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊
  have hkT : k ≤ ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (by positivity))
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    obtain ⟨s, hst, -, hjump⟩ := ht 1 zero_lt_one
    have hks : ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hst.le) (by positivity))).trans_eq hkeq)
    rw [show ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ = 0 from hkeq, hks, sub_self, abs_zero] at hjump
    linarith
  have hprev_lt : ((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) < (t : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (k : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ) := Nat.floor_le (by positivity)
    have h2 : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.sub_lt hk_pos zero_lt_one
    linarith
  let δ : ℝ := (t : ℝ) - ((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)
  obtain ⟨s, hst, hs_close, hjump⟩ := ht δ (sub_pos.mpr hprev_lt)
  have hs_gt : ((k - 1 : ℕ) : ℝ) < ((n : ℝ) + 1) * (s : ℝ) := by
    have h1 : ((k - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) < (s : ℝ) := by dsimp only [δ] at hs_close; linarith
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp h1
    linarith
  have hks_ge : k - 1 ≤ ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ := Nat.le_floor hs_gt.le
  have hks_le : ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ ≤ k :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst.le) (by positivity))
  have hks_ne : ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ ≠ k := fun heq ↦ by
    change ε < |a k - a ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊| at hjump
    rw [heq, sub_self, abs_zero] at hjump; linarith
  have hks_eq : ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ = k - 1 := by omega
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hkT⟩, ?_⟩
  change ε < |a k - a ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊| at hjump
  rwa [hks_eq] at hjump

private lemma tendsto_jump_rescaledStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧
        ε < |cbp.rescaledStepProcess n ω t - cbp.rescaledStepProcess n ω s|}) atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n ↦ (4 / ε ^ 2) * ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
    (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊,
      (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P
  have hL_tend : Tendsto (fun n ↦ ENNReal.ofReal (L n)) atTop (𝓝 0) := by
    have h0 : Tendsto L atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hcrit.tendsto_expectation_martingaleDiff_sq_indicator
          (NNReal.coe_nonneg T) (half_pos hε)).const_mul (4 / ε ^ 2)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop ⌈2 * hcrit.α / ε⌉₊] with n hn
  have hα_small : hcrit.α / ((n : ℝ) + 1) ≤ ε / 2 := by
    have h1 : 2 * hcrit.α / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : 2 * hcrit.α ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hcrit.α_pos]
  let N : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊
  let F : Ω → ℝ := fun ω ↦ (1 / ((n : ℝ) + 1) ^ 2) *
    ∑ k ∈ Finset.Icc 1 N, (hcrit.martingaleDiff k ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|} 1 ω
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have hF_int : Integrable F P := by
    refine (integrable_finsetSum (Finset.Icc 1 N) fun k _ ↦ ?_).const_mul _
    have hmeas : AEStronglyMeasurable (fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) P := by
      have hset : MeasurableSet {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hcrit.measurable_martingaleDiff k))
      exact (((hcrit.measurable_martingaleDiff k).pow_const 2).mul
        (measurable_const.indicator hset)).aestronglyMeasurable
    refine ((hcrit.memLp_martingaleDiff k).integrable_sq).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))]
    by_cases hω : ω ∈ {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|}
    · simp [hω]
    · simp [hω, sq_nonneg]
  have hsub : {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧
        ε < |cbp.rescaledStepProcess n ω t - cbp.rescaledStepProcess n ω s|} ⊆
      {ω | (ε / 2) ^ 2 ≤ F ω} := fun ω hω ↦ by
    obtain ⟨k, hk, hjump⟩ := exists_step_jump_of_jump
      (a := fun j ↦ (1 / ((n : ℝ) + 1)) * cbp.genReal j ω) hε hω
    have hdiff_eq : (1 / ((n : ℝ) + 1)) * cbp.genReal k ω -
        (1 / ((n : ℝ) + 1)) * cbp.genReal (k - 1) ω =
        (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω + hcrit.α / ((n : ℝ) + 1) := by
      rw [hcrit.martingaleDiff_def]; ring
    rw [hdiff_eq] at hjump
    have htri := abs_add_le ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω)
      (hcrit.α / ((n : ℝ) + 1))
    rw [abs_of_pos (div_pos hcrit.α_pos (by positivity))] at htri
    have hMk_gt : ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω| := by
      have h1 : ε / 2 < |(1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω| := by linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
        one_div_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
      linarith
    have hterm_ge : (ε / 2) ^ 2 ≤ (1 / ((n : ℝ) + 1) ^ 2) *
        ((hcrit.martingaleDiff k ω) ^ 2 *
          Set.indicator {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) := by
      rw [Set.indicator_of_mem hMk_gt, Pi.one_apply, mul_one, ← sq_abs (hcrit.martingaleDiff k ω)]
      have hsq : (((n : ℝ) + 1) * (ε / 2)) ^ 2 ≤ |hcrit.martingaleDiff k ω| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hMk_gt.le 2
      calc (ε / 2) ^ 2 = (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * (ε / 2)) ^ 2 := by
            field_simp
        _ ≤ (1 / ((n : ℝ) + 1) ^ 2) * |hcrit.martingaleDiff k ω| ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    refine hterm_ge.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (f := fun j ↦ (hcrit.martingaleDiff j ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * (ε / 2) < |hcrit.martingaleDiff j ω'|} 1 ω)
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)) hk
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF_nn) hF_int ((ε / 2) ^ 2)
  have hreal : P.real {ω | (ε / 2) ^ 2 ≤ F ω} ≤ L n := by
    have h1 : (ε / 2) ^ 2 * P.real {ω | (ε / 2) ^ 2 ≤ F ω} ≤ ∫ ω, F ω ∂P := by
      simpa only [Measure.real_def] using hmarkov
    have h2 : L n = (1 / (ε / 2) ^ 2) * ∫ ω, F ω ∂P := by dsimp only [L, F]; ring
    rw [h2, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos (half_pos hε))]
    linarith
  calc P {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∀ δ : ℝ, 0 < δ →
        ∃ s : ℝ≥0, s < t ∧ (t : ℝ) - (s : ℝ) < δ ∧
          ε < |cbp.rescaledStepProcess n ω t - cbp.rescaledStepProcess n ω s|}
      ≤ P {ω | (ε / 2) ^ 2 ≤ F ω} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (ε / 2) ^ 2 ≤ F ω}) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    _ ≤ ENNReal.ofReal (L n) := ENNReal.ofReal_le_ofReal hreal

private lemma tendsto_integral_of_tendsto_of_ae_continuousAt
    {μs : ℕ → ProbabilityMeasure (SkorokhodSpace ℝ)} {ν : ProbabilityMeasure (SkorokhodSpace ℝ)}
    (hlim : Tendsto μs atTop (𝓝 ν)) {f : SkorokhodSpace ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ M)
    (hf_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace ℝ)), ContinuousAt f x) :
    Tendsto (fun j ↦ ∫ x, f x ∂(μs j : Measure (SkorokhodSpace ℝ))) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure (SkorokhodSpace ℝ)))) := by
  let _ : PseudoMetricSpace (SkorokhodSpace ℝ) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace ℝ)
  have hmap : Tendsto (fun j ↦ (μs j).map f) atTop (𝓝 (ν.map f)) :=
    ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto (Φn := fun _ ↦ f) (Φ := f) hlim
      (fun _ ↦ hf_meas.aemeasurable) hf_meas.aemeasurable
      (hf_cont.mono fun x hx u hu ↦ hx.tendsto.comp hu)
  let clamp : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y : ℝ ↦ max (-M) (min M y),
        continuous_const.max (continuous_const.min continuous_id)⟩ (2 * M) fun y₁ y₂ ↦ by
      change |max (-M) (min M y₁) - max (-M) (min M y₂)| ≤ 2 * M
      rw [abs_le]
      have h1l : -M ≤ max (-M) (min M y₁) := le_max_left _ _
      have h1u : max (-M) (min M y₁) ≤ M := max_le (by linarith) (min_le_left _ _)
      have h2l : -M ≤ max (-M) (min M y₂) := le_max_left _ _
      have h2u : max (-M) (min M y₂) ≤ M := max_le (by linarith) (min_le_left _ _)
      constructor <;> linarith
  have hclamp_eq : ∀ x, clamp (f x) = f x := fun x ↦ by
    have hbd := abs_le.mp (hf_bd x)
    change max (-M) (min M (f x)) = f x
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) clamp
  have hrew : ∀ (μ : ProbabilityMeasure (SkorokhodSpace ℝ)),
      ∫ y, clamp y ∂((μ.map f : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫ x, f x ∂(μ : Measure (SkorokhodSpace ℝ)) := fun μ ↦ by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hf_meas.aemeasurable
      clamp.continuous.aestronglyMeasurable]
    simp_rw [hclamp_eq]
  simpa only [hrew] using hint

/-- **C-tightness characterization of subsequential limits of $W_{n+1}$**: every subsequential
weak limit $\nu$ of the rescaled step processes `cbp.rescaledStepProcess` on `SkorokhodSpace ℝ`
is supported on continuous, nonnegative paths starting at $0$. -/
theorem ae_continuous_nonneg_zero_of_tendsto_rescaledStepProcess
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure (SkorokhodSpace ℝ)}
    (hlim : Tendsto (fun j ↦
      @Measure.toProbabilityMeasure _ _ (P.map (cbp.rescaledStepProcess (φ j)))
        ((Measure.isProbabilityMeasure_map_iff
          (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable).mpr inferInstance))
      atTop (𝓝 ν)) :
    (∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)), Continuous (x : ℝ≥0 → ℝ)) ∧
    (∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)), x 0 = 0) ∧
    (∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)), ∀ t : ℝ≥0, 0 ≤ x t) := by
  have hprob : ∀ j, IsProbabilityMeasure (P.map (cbp.rescaledStepProcess (φ j))) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff
      (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable).mpr inferInstance
  let μs : ℕ → ProbabilityMeasure (SkorokhodSpace ℝ) := fun j ↦
    (P.map (cbp.rescaledStepProcess (φ j))).toProbabilityMeasure
  have hlim' : Tendsto μs atTop (𝓝 ν) := hlim
  have hcont : ∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)),
      Continuous (x : ℝ≥0 → ℝ) :=
    ae_continuous_of_tendsto_skorokhod_of_jump_vanishing
      (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
      (X := fun j ↦ cbp.rescaledStepProcess (φ j))
      (fun j ↦ cbp.measurable_rescaledStepProcess (φ j)) hlim'
      (fun T ε hε ↦ (hcrit.tendsto_jump_rescaledStepProcess T hε).comp hφ.tendsto_atTop)
  have hzero : ∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)), x 0 = 0 := by
    let f₀ : SkorokhodSpace ℝ → ℝ := fun x ↦ min |x 0| 1
    have hf₀_meas : Measurable f₀ :=
      (continuous_abs.measurable.comp (SkorokhodSpace.measurable_eval 0)).min measurable_const
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ le_min (abs_nonneg _) zero_le_one
    have hf₀_bd : ∀ x, |f₀ x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (hf₀_nn x)]; exact min_le_right _ _
    have hf₀_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace ℝ)), ContinuousAt f₀ x :=
      Eventually.of_forall fun x ↦
        ((SkorokhodSpace.continuousAt_eval_of_continuousAt
          (SkorokhodSpace.continuousAt_zero x)).abs).min continuousAt_const
    have h1 := tendsto_integral_of_tendsto_of_ae_continuousAt hlim' zero_le_one
      hf₀_meas hf₀_bd hf₀_cont
    have h2 : Tendsto (fun j ↦ ∫ x, f₀ x ∂(μs j : Measure (SkorokhodSpace ℝ))) atTop (𝓝 0) := by
      have hrew : ∀ j, ∫ x, f₀ x ∂(μs j : Measure (SkorokhodSpace ℝ)) =
          ∫ ω, min |(1 / ((φ j : ℝ) + 1)) * cbp.genReal 0 ω| 1 ∂P := fun j ↦ by
        rw [show (μs j : Measure (SkorokhodSpace ℝ)) = P.map (cbp.rescaledStepProcess (φ j)) from
          Measure.coe_toProbabilityMeasure _,
          integral_map (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable
          hf₀_meas.aestronglyMeasurable]
        simp [f₀, cbp.rescaledStepProcess_apply]
      simp_rw [hrew]
      have hpt : ∀ ω, Tendsto (fun j ↦ min |(1 / ((φ j : ℝ) + 1)) * cbp.genReal 0 ω| 1)
          atTop (𝓝 0) := fun ω ↦ by
        have ht : Tendsto (fun j ↦ (1 / ((φ j : ℝ) + 1)) * cbp.genReal 0 ω) atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [Function.comp_def, zero_mul] using
            (hinv.comp hφ.tendsto_atTop).mul_const (cbp.genReal 0 ω)
        simpa only [abs_zero, min_eq_left zero_le_one] using
          (ht.abs).min (tendsto_const_nhds (x := (1 : ℝ)))
      have hmeas_j : ∀ j, AEStronglyMeasurable
          (fun ω ↦ min |(1 / ((φ j : ℝ) + 1)) * cbp.genReal 0 ω| 1) P := fun j ↦
        ((continuous_abs.measurable.comp
          (measurable_const.mul (cbp.measurable_genReal 0))).min
          measurable_const).aestronglyMeasurable
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) hmeas_j (integrable_const 1)
        (fun j ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
          exact min_le_right _ _)
        (Eventually.of_forall hpt)
    have hint0 : ∫ x, f₀ x ∂(ν : Measure (SkorokhodSpace ℝ)) = 0 := tendsto_nhds_unique h1 h2
    have hf₀_int : Integrable f₀ (ν : Measure (SkorokhodSpace ℝ)) :=
      (integrable_const 1).mono' hf₀_meas.aestronglyMeasurable (Eventually.of_forall hf₀_bd)
    have hae0 : f₀ =ᵐ[(ν : Measure (SkorokhodSpace ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ hf₀_nn x) hf₀_int).mp hint0
    refine hae0.mono fun x hx ↦ ?_
    change min |x 0| 1 = 0 at hx
    rcases min_cases |x 0| 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact abs_eq_zero.mp (hmin ▸ hx)
    · linarith
  have hnonneg_q : ∀ q : ℚ≥0, ∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)),
      0 ≤ x (q : ℝ≥0) := by
    intro q
    let fq : SkorokhodSpace ℝ → ℝ := fun x ↦ min (max (-x (q : ℝ≥0)) 0) 1
    have hfq_meas : Measurable fq :=
      (((SkorokhodSpace.measurable_eval (q : ℝ≥0)).neg).max measurable_const).min measurable_const
    have hfq_nn : ∀ x, 0 ≤ fq x := fun x ↦ le_min (le_max_right _ _) zero_le_one
    have hfq_bd : ∀ x, |fq x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (hfq_nn x)]; exact min_le_right _ _
    have hfq_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace ℝ)), ContinuousAt fq x :=
      hcont.mono fun x hx ↦
        (((SkorokhodSpace.continuousAt_eval_of_continuousAt (t := (q : ℝ≥0))
          hx.continuousAt).neg).max continuousAt_const).min continuousAt_const
    have h1 := tendsto_integral_of_tendsto_of_ae_continuousAt hlim' zero_le_one
      hfq_meas hfq_bd hfq_cont
    have h2 : ∀ j, ∫ x, fq x ∂(μs j : Measure (SkorokhodSpace ℝ)) = 0 := fun j ↦ by
      rw [show (μs j : Measure (SkorokhodSpace ℝ)) = P.map (cbp.rescaledStepProcess (φ j)) from
        Measure.coe_toProbabilityMeasure _,
        integral_map (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable
        hfq_meas.aestronglyMeasurable]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      have hnn := cbp.rescaledStepProcess_nonneg (φ j) ω (q : ℝ≥0)
      change min (max (-(cbp.rescaledStepProcess (φ j) ω (q : ℝ≥0))) 0) 1 = 0
      rw [max_eq_right (by linarith), min_eq_left zero_le_one]
    have hint0 : ∫ x, fq x ∂(ν : Measure (SkorokhodSpace ℝ)) = 0 :=
      tendsto_nhds_unique h1 (by simp_rw [h2]; exact tendsto_const_nhds)
    have hfq_int : Integrable fq (ν : Measure (SkorokhodSpace ℝ)) :=
      (integrable_const 1).mono' hfq_meas.aestronglyMeasurable (Eventually.of_forall hfq_bd)
    have hae0 : fq =ᵐ[(ν : Measure (SkorokhodSpace ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ hfq_nn x) hfq_int).mp hint0
    refine hae0.mono fun x hx ↦ ?_
    change min (max (-x (q : ℝ≥0)) 0) 1 = 0 at hx
    rcases min_cases (max (-x (q : ℝ≥0)) 0) 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hmax0 : max (-x (q : ℝ≥0)) 0 = 0 := hmin ▸ hx
      linarith [le_max_left (-x (q : ℝ≥0)) 0]
    · linarith
  have hnonneg : ∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)),
      ∀ t : ℝ≥0, 0 ≤ x t := by
    have : Countable ℚ≥0 :=
      Function.Injective.countable (f := fun q : ℚ≥0 ↦ (q : ℚ)) (fun _ _ h ↦ NNRat.coe_inj.mp h)
    have hall : ∀ᵐ (x : SkorokhodSpace ℝ) ∂(ν : Measure (SkorokhodSpace ℝ)),
        ∀ q : ℚ≥0, 0 ≤ x (q : ℝ≥0) :=
      ae_all_iff.mpr hnonneg_q
    filter_upwards [hcont, hall] with x hx_cont hx_q t
    have hclosed : IsClosed (x ⁻¹' Set.Ici 0) := isClosed_Ici.preimage hx_cont
    have hsub : Set.range (fun q : ℚ≥0 ↦ (q : ℝ≥0)) ⊆ x ⁻¹' Set.Ici 0 := by
      rintro _ ⟨q, rfl⟩; exact hx_q q
    have hdense : Dense (Set.range (fun q : ℚ≥0 ↦ (q : ℝ≥0))) := by
      rw [Metric.dense_iff]
      intro u r hr
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (u : ℝ) + r by linarith)
      have hq_nn : 0 ≤ q := by
        have h0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg u).trans hq1.le
        exact_mod_cast h0
      let q' : ℚ≥0 := ⟨q, hq_nn⟩
      refine ⟨(q' : ℝ≥0), ?_, ⟨q', rfl⟩⟩
      change dist (q' : ℝ≥0) u < r
      rw [NNReal.dist_eq, abs_of_pos (by change 0 < (q : ℝ) - (u : ℝ); linarith)]
      change (q : ℝ) - (u : ℝ) < r; linarith
    exact hclosed.closure_subset_iff.mpr hsub (hdense t)
  exact ⟨hcont, hzero, hnonneg⟩

end IsCriticalCBP

end Papers.arxiv_2112_09887
