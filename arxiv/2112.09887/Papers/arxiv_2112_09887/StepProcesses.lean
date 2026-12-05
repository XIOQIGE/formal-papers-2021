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

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Papers.arxiv_2112_09887.CriticalMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Step Processes, Martingale Differences, and Ispány–Pap Conditions (i)–(ii)

This module formalizes the martingale differences $M_k$, the càdlàg step processes
$W_{n+1}, \mathcal{M}_{n+1} \in D([0, \infty), \mathbb{R})$ (`ProbabilityTheory.SkorokhodSpace ℝ`),
and the verification of conditions (i) and (ii) of the Ispány–Pap functional limit theorem from
Section 3 of González, Martín-Chávez, and del Puerto (`arXiv:2112.09887`,
*Stochastic Models* 39(1), 2023, 232–248) under standard Lean axioms:

1. **Martingale differences $M_k = Z_k - Z_{k-1} - \alpha$**:
   `IsCriticalCBP.martingaleDiff`, `IsCriticalCBP.condExp_martingaleDiff_eq_zero`,
   `IsCriticalCBP.condExp_martingaleDiff_sq_eq`, and
   `IsCriticalCBP.integral_martingaleDiff_sq_le`.
2. **Càdlàg step processes $W_{n+1}, \mathcal{M}_{n+1} \in D([0, \infty), \mathbb{R})$**:
   `ControlledBranchingProcess.rescaledStepProcess`, `IsCriticalCBP.martingaleStepProcess`,
   `IsCriticalCBP.martingaleStepProcess_apply_eq`, and Borel measurability
   (`measurable_rescaledStepProcess`, `measurable_martingaleStepProcess`).
3. **Ispány–Pap initial condition and conditions (i) and (ii)**:
   - Initial convergence $\mathcal{M}_{n+1}(0) = \frac{1}{n+1} Z_0 \to 0$ almost surely and in
     probability (`tendsto_martingaleStepProcess_zero_ae`,
     `tendstoInMeasure_martingaleStepProcess_zero`).
   - Condition (i) (`condExp_martingaleStep_drift_eq_zero`,
     `tendstoInMeasure_sup_condExp_martingaleStep_drift`):
     $\sup_{t \in [0, T]} |\sum_{k=1}^{\lfloor (n+1)t \rfloor} E[U_{n+1}(k) \mid \mathcal{F}_{k-1}]|
     \xrightarrow{P} 0$.
   - Condition (ii): exact Riemann integral formula for
     $\int_0^t (\mathcal{M}_{n+1}(s) + \alpha s)^+\,\mathrm{d}s$
     (`integral_martingaleStep_add_drift`), exact conditional quadratic variation sum
     (`sum_condExp_martingaleStep_sq_eq`), $L^1$ and in-probability convergence of the boundary
     and control-variance remainder terms,
     and full verification of Condition (ii) (`tendstoInMeasure_condVar_sub_integral`,
     `tendstoInMeasure_sup_condVar_sub_integral`).

## Main declarations

* `Papers.arxiv_2112_09887.IsCriticalCBP.martingaleDiff`: $M_k = Z_k - Z_{k-1} - \alpha$.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.rescaledStepProcess`:
  $W_{n+1}(t) = (n+1)^{-1} Z_{\lfloor (n+1)t \rfloor} \in D([0, \infty), \mathbb{R})$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.martingaleStepProcess`:
  $\mathcal{M}_{n+1}(t) = (n+1)^{-1}(Z_0 + \sum_{k=1}^{\lfloor (n+1)t \rfloor} M_k) \in
  D([0, \infty), \mathbb{R})$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.integral_martingaleDiff_sq_le`: eq. (11).
* `Papers.arxiv_2112_09887.IsCriticalCBP.martingaleStepProcess_apply_eq`:
  eq. (8).
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendstoInMeasure_sup_condExp_martingaleStep_drift`:
  Ispány–Pap condition (i) (`a)`).
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendstoInMeasure_sup_condVar_sub_integral`:
  Ispány–Pap condition (ii) (`b)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 3, eqs. (8)–(14): all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2112_09887

/-! ### 1. Fractional moment and Markov in-probability helpers -/

section Helpers

/-- Concave fractional-power expectation inequality: for any $p \in [0, 1)$ and nonnegative
integrable $f : \Omega \to \mathbb{R}$ on a probability space,
$E[f^p] \le (E[f])^p$ (proved via weighted AM-GM). -/
lemma integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Integrable (fun ω ↦ (f ω) ^ p) P ∧
      ∫ ω, (f ω) ^ p ∂P ≤ (∫ ω, f ω ∂P) ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hpt_bound : ∀ (R : ℝ), 0 < R → ∀ ω,
        (f ω) ^ p ≤ p * R ^ (p - 1) * f ω + (1 - p) * R ^ p := by
      intro R hR ω
      have hgm := Real.geom_mean_le_arith_mean2_weighted hp_pos.le h1p.le
        (div_nonneg (hf_nn ω) hR.le) zero_le_one (add_sub_cancel p 1)
      rw [Real.one_rpow, mul_one, Real.div_rpow (hf_nn ω) hR.le] at hgm
      have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hR.le p)
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR p).ne'] at hmul
      calc (f ω) ^ p
          ≤ (p * (f ω / R) + (1 - p) * 1) * R ^ p := hmul
        _ = p * (R⁻¹ * R ^ p) * f ω + (1 - p) * R ^ p := by
            rw [div_eq_mul_inv]; ring
        _ = p * R ^ (p - 1) * f ω + (1 - p) * R ^ p := by
            have hr : R⁻¹ * R ^ p = R ^ (p - 1) := by
              rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_neg_one, mul_comm]
            rw [hr]
    have hint_p : Integrable (fun ω ↦ (f ω) ^ p) P := by
      refine Integrable.mono'
        (((hf_int.const_mul (p * (1 : ℝ) ^ (p - 1))).add
          (integrable_const ((1 - p) * (1 : ℝ) ^ p))))
        (hf_meas.pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn ω) p)]
      exact hpt_bound 1 zero_lt_one ω
    refine ⟨hint_p, ?_⟩
    rcases eq_or_lt_of_le (integral_nonneg (f := f) hf_nn) with h0 | hpos
    · have hae_zero : f =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp h0.symm
      have hae_pow_zero : (fun ω ↦ (f ω) ^ p) =ᵐ[P] 0 := by
        filter_upwards [hae_zero] with ω hω
        simp [hω, Real.zero_rpow hp_pos.ne']
      rw [integral_congr_ae hae_pow_zero, Pi.zero_def, integral_zero, ← h0,
        Real.zero_rpow hp_pos.ne']
    · set R : ℝ := ∫ ω, f ω ∂P
      have hlin : Integrable (fun ω ↦ p * R ^ (p - 1) * f ω + (1 - p) * R ^ p) P :=
        (hf_int.const_mul _).add (integrable_const _)
      calc ∫ ω, (f ω) ^ p ∂P
          ≤ ∫ ω, (p * R ^ (p - 1) * f ω + (1 - p) * R ^ p) ∂P :=
            integral_mono hint_p hlin (hpt_bound R hpos)
        _ = p * (R ^ (p - 1) * R) + (1 - p) * R ^ p := by
            rw [integral_add (hf_int.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
            dsimp only [R]
            ring
        _ = p * R ^ p + (1 - p) * R ^ p := by
            have hr : R ^ (p - 1) * R = R ^ p := by
              conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
            rw [hr]
        _ = R ^ p := by ring

/-- Markov inequality helper for nonnegative integrable sequences converging to $0$ in $L^1(P)$:
if $0 \le f_n$ and $E[f_n] \to 0$, then $f_n \to 0$ in probability (`TendstoInMeasure`). -/
lemma tendstoInMeasure_of_tendsto_integral_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_nn : ∀ n ω, 0 ≤ f n ω) (hf_int : ∀ n, Integrable (f n) P)
    (hf_lim : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((hf_lim.div_const ε).trans_eq (by rw [zero_div]))
  have hsub : {ω | ε ≤ dist (f n ω) ((0 : Ω → ℝ) ω)} ⊆ {ω | ε ≤ f n ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg (hf_nn n ω)] at hω ⊢
    exact hω
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (hf_nn n)) (hf_int n) ε
  exact (le_div_iff₀' hε).mpr
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε.le).trans hmark)

/-- Comparison helper for convergence in probability: if $0 \le f_n \le g_n$ almost surely for
every $n$ and $g_n \xrightarrow{P} 0$, then $f_n \xrightarrow{P} 0$. -/
lemma tendstoInMeasure_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hfg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω ∧ f n ω ≤ g n ω)
    (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hg ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hg ε hε)
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hfg n] with ω ⟨hf_nn, hle⟩ hω
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg hf_nn] at hω
  rw [abs_of_nonneg (hf_nn.trans hle)]
  exact hω.trans hle

end Helpers

/-! ### 2. Rescaled step process $W_{n+1} \in D([0, \infty), \mathbb{R})$ -/

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Rescaled càdlàg step process $W_{n+1}(t) = (n+1)^{-1} Z_{\lfloor (n+1)t \rfloor}$ taking values
in `ProbabilityTheory.SkorokhodSpace ℝ` ($D([0, \infty), \mathbb{R})$). -/
noncomputable def rescaledStepProcess (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) :
    ProbabilityTheory.SkorokhodSpace ℝ where
  toFun t := (1 / ((n : ℝ) + 1)) * cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω
  isCadlag' := ProbabilityTheory.isCadlag_floor_mul
    (fun k : ℕ ↦ (1 / ((n : ℝ) + 1)) * cbp.genReal k ω) (by positivity)

/-- Pointwise evaluation of `cbp.rescaledStepProcess n`. -/
@[simp, grind =]
lemma rescaledStepProcess_apply (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) :
    cbp.rescaledStepProcess n ω t =
      (1 / ((n : ℝ) + 1)) * cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω := rfl

/-- Nonnegativity of `cbp.rescaledStepProcess n ω t`. -/
theorem rescaledStepProcess_nonneg (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) :
    0 ≤ cbp.rescaledStepProcess n ω t :=
  mul_nonneg (by positivity) (cbp.genReal_nonneg _ _)

/-- Borel measurability of `cbp.rescaledStepProcess n : Ω → SkorokhodSpace ℝ`. -/
theorem measurable_rescaledStepProcess (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Measurable (cbp.rescaledStepProcess n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cbp.rescaledStepProcess n) inferInstance ≤ mΩ
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact (measurable_const.mul (cbp.measurable_genReal _)).comp measurable_id

end ControlledBranchingProcess

/-! ### 3. Martingale differences and step processes $\mathcal{M}_{n+1}$ -/

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-- Martingale difference $M_k = Z_k - E[Z_k \mid \mathcal{F}_{k-1}] = Z_k - Z_{k-1} - \alpha$
for $k \ge 1$. -/
noncomputable def martingaleDiff (hcrit : IsCriticalCBP cbp) (k : ℕ) (ω : Ω) : ℝ :=
  cbp.genReal k ω - cbp.genReal (k - 1) ω - hcrit.α

/-- Definitional unfolding of `IsCriticalCBP.martingaleDiff`. -/
lemma martingaleDiff_def (hcrit : IsCriticalCBP cbp) (k : ℕ) (ω : Ω) :
    hcrit.martingaleDiff k ω = cbp.genReal k ω - cbp.genReal (k - 1) ω - hcrit.α := rfl

/-- Measurability of `hcrit.martingaleDiff k`. -/
theorem measurable_martingaleDiff (hcrit : IsCriticalCBP cbp) (k : ℕ) :
    Measurable (hcrit.martingaleDiff k) :=
  ((cbp.measurable_genReal k).sub (cbp.measurable_genReal (k - 1))).sub measurable_const

/-- Square-integrability of `hcrit.martingaleDiff k` for a critical CBP. -/
theorem memLp_martingaleDiff (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] (k : ℕ) :
    MemLp (hcrit.martingaleDiff k) 2 P :=
  ((hcrit.memLp_genReal k).sub (hcrit.memLp_genReal (k - 1))).sub (memLp_const _)

/-- Martingale difference property: $E[M_k \mid \mathcal{F}_{k-1}] = 0$ almost surely for all
$k \ge 1$. -/
theorem condExp_martingaleDiff_eq_zero (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (k : ℕ) (hk : 1 ≤ k) :
    P[hcrit.martingaleDiff k | cbp.natFiltration (k - 1)] =ᵐ[P] 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hdef : hcrit.martingaleDiff (r + 1) =
      cbp.genReal (r + 1) - (fun ω ↦ cbp.genReal r ω + hcrit.α) := by
    ext ω; simp [martingaleDiff, sub_sub]
  rw [hdef]
  have hmeas_g : StronglyMeasurable[cbp.natFiltration r] (fun ω ↦ cbp.genReal r ω + hcrit.α) :=
    ((cbp.measurable_genReal_natFiltration r).add measurable_const).stronglyMeasurable
  have hint_g : Integrable (fun ω ↦ cbp.genReal r ω + hcrit.α) P :=
    ((hcrit.memLp_genReal r).integrable one_le_two).add (integrable_const _)
  filter_upwards [condExp_sub ((hcrit.memLp_genReal (r + 1)).integrable one_le_two) hint_g
      (cbp.natFiltration r),
    hcrit.condExp_genReal_succ_eq_add_alpha r,
    (condExp_of_stronglyMeasurable (cbp.natFiltration.le r) hmeas_g hint_g).eventuallyEq] with
    ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]

/-- Zero unconditional expectation $E[M_k] = 0$ for all $k \ge 1$. -/
theorem integral_martingaleDiff_eq_zero (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, hcrit.martingaleDiff k ω ∂P = 0 := by
  rw [← integral_condExp (cbp.natFiltration.le (k - 1))]
  exact integral_eq_zero_of_ae (hcrit.condExp_martingaleDiff_eq_zero k hk)

/-- Conditional second moment of $M_k$ for $k \ge 1$:
$E[M_k^2 \mid \mathcal{F}_{k-1}] = \sigma^2 \varepsilon(Z_{k-1}) + m^2 \nu^2(Z_{k-1})$
almost surely. -/
theorem condExp_martingaleDiff_sq_eq (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (k : ℕ) (hk : 1 ≤ k) :
    P[(fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2) | cbp.natFiltration (k - 1)] =ᵐ[P]
      fun ω ↦ cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
        cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have heq : (fun ω ↦ (hcrit.martingaleDiff (r + 1) ω) ^ 2) =
      fun ω ↦ (cbp.genReal (r + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen r ω)) ^ 2 := by
    ext ω
    simp only [martingaleDiff, Nat.add_sub_cancel]
    rw [hcrit.controlMean_eq, genReal_def, mul_comm cbp.offspringMean, mul_assoc,
      inv_mul_cancel₀ hcrit.offspringMean_pos.ne', mul_one]
    simp only [genReal_def]
    ring
  rw [heq]
  exact hcrit.condExp_sq_sub_condExp_genReal_succ r

/-- **Equation (11)**: second moment bound $E[M_k^2] \le M_1 + M_2(k - 1)$
for all $k \ge 1$ with explicit constants $M_1, M_2 \ge 0$. -/
theorem integral_martingaleDiff_sq_le (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (hcrit.martingaleDiff k ω) ^ 2 ∂P ≤ M₁ + M₂ * ((k - 1 : ℕ) : ℝ) := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hlin⟩ := hcrit.exists_linear_bound_integral_condVar
  refine ⟨M₁, M₂, hM₁, hM₂, fun k hk ↦ ?_⟩
  have heq : (fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2) =
      fun ω ↦ (cbp.genReal k ω -
        cbp.offspringMean * cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 := by
    ext ω
    simp only [martingaleDiff]
    rw [hcrit.controlMean_eq, genReal_def, mul_comm cbp.offspringMean, mul_assoc,
      inv_mul_cancel₀ hcrit.offspringMean_pos.ne', mul_one]
    simp only [genReal_def]
    ring
  rw [heq]
  exact hlin k hk

/-- Random step process
$\mathcal{M}_{n+1}(t) = (n+1)^{-1} (Z_0 + \sum_{k=1}^{\lfloor (n+1)t \rfloor} M_k)$
taking values in `ProbabilityTheory.SkorokhodSpace ℝ` ($D([0, \infty), \mathbb{R})$). -/
noncomputable def martingaleStepProcess (hcrit : IsCriticalCBP cbp) (n : ℕ) (ω : Ω) :
    ProbabilityTheory.SkorokhodSpace ℝ where
  toFun t := (1 / ((n : ℝ) + 1)) *
    (cbp.genReal 0 ω + ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, hcrit.martingaleDiff k ω)
  isCadlag' := ProbabilityTheory.isCadlag_floor_mul
    (fun K : ℕ ↦ (1 / ((n : ℝ) + 1)) *
      (cbp.genReal 0 ω + ∑ k ∈ Finset.Icc 1 K, hcrit.martingaleDiff k ω))
    (by positivity)

private lemma genReal_zero_add_sum_martingaleDiff (hcrit : IsCriticalCBP cbp) (ω : Ω) :
    ∀ K : ℕ, cbp.genReal 0 ω + ∑ k ∈ Finset.Icc 1 K, hcrit.martingaleDiff k ω =
      cbp.genReal K ω - (K : ℝ) * hcrit.α
  | 0 => by simp
  | K + 1 => by
      have ih := hcrit.genReal_zero_add_sum_martingaleDiff ω K
      have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrearr : cbp.genReal 0 ω +
          (hcrit.martingaleDiff (K + 1) ω + ∑ k ∈ Finset.Icc 1 K, hcrit.martingaleDiff k ω) =
          (cbp.genReal 0 ω + ∑ k ∈ Finset.Icc 1 K, hcrit.martingaleDiff k ω) +
          hcrit.martingaleDiff (K + 1) ω := by ring
      rw [hrearr, ih]
      simp only [martingaleDiff, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- **Equation (8)**: telescoping representation of the martingale step
process:
$\mathcal{M}_{n+1}(t) = \frac{1}{n+1} Z_{\lfloor (n+1)t \rfloor} -
\frac{\lfloor (n+1)t \rfloor}{n+1} \alpha$. -/
theorem martingaleStepProcess_apply_eq (hcrit : IsCriticalCBP cbp) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    hcrit.martingaleStepProcess n ω t =
      (1 / ((n : ℝ) + 1)) * cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω -
        (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α := by
  change (1 / ((n : ℝ) + 1)) *
    (cbp.genReal 0 ω + ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, hcrit.martingaleDiff k ω) = _
  rw [hcrit.genReal_zero_add_sum_martingaleDiff]
  ring

/-- Borel measurability of `hcrit.martingaleStepProcess n : Ω → SkorokhodSpace ℝ`. -/
theorem measurable_martingaleStepProcess (hcrit : IsCriticalCBP cbp) (n : ℕ) :
    Measurable (hcrit.martingaleStepProcess n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (hcrit.martingaleStepProcess n) inferInstance ≤ mΩ
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have hmeas_t : Measurable (fun ω ↦ hcrit.martingaleStepProcess n ω t) := by
    have heq : (fun ω ↦ hcrit.martingaleStepProcess n ω t) =
        fun ω ↦ (1 / ((n : ℝ) + 1)) * cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω -
          (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α :=
      funext fun ω ↦ hcrit.martingaleStepProcess_apply_eq n ω t
    rw [heq]
    exact (measurable_const.mul (cbp.measurable_genReal _)).sub measurable_const
  exact hmeas_t

/-! ### 4. Ispány–Pap initial condition and Condition (i) -/

/-- Initial convergence for Ispány–Pap:
$\mathcal{M}_{n+1}(0)(\omega) = (n+1)^{-1} Z_0(\omega) \to 0$ everywhere (hence a.s. and in
probability) as $n \to \infty$. -/
theorem tendsto_martingaleStepProcess_zero_pointwise (hcrit : IsCriticalCBP cbp) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ hcrit.martingaleStepProcess n ω 0) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ hcrit.martingaleStepProcess n ω 0) =
      fun n : ℕ ↦ cbp.genReal 0 ω * (1 / ((n : ℝ) + 1)) := by
    ext n
    simp only [martingaleStepProcess_apply_eq, NNReal.coe_zero, mul_zero, Nat.floor_zero,
      Nat.cast_zero, zero_div, zero_mul, sub_zero]
    ring
  rw [heq, ← mul_zero (cbp.genReal 0 ω)]
  exact tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Ispány–Pap Condition (i) (`a)` in Section 3)**: the sum of conditional drifts
$\sum_{k=1}^{\lfloor (n+1)t \rfloor} E[(n+1)^{-1} M_k \mid \mathcal{F}_{k-1}]$ vanishes
almost surely for every $n \in \mathbb{N}$ and $t \in \mathbb{R}_{\ge 0}$. -/
theorem condExp_martingaleStep_drift_eq_zero (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
      P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
        cbp.natFiltration (k - 1)] ω = 0 := by
  have hall : ∀ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
      P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
        cbp.natFiltration (k - 1)] =ᵐ[P] 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsmul : (fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') =
        (1 / ((n : ℝ) + 1)) • hcrit.martingaleDiff k := by
      ext ω'; simp [smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (1 / ((n : ℝ) + 1)) (hcrit.martingaleDiff k)
        (cbp.natFiltration (k - 1)),
      hcrit.condExp_martingaleDiff_eq_zero k hk1] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hall' := (Filter.eventually_all_finset (Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊)).mpr hall
  filter_upwards [hall'] with ω hω
  exact Finset.sum_eq_zero hω

/-- **Ispány–Pap Condition (i) (`a)` in Section 3)**: for every $T \in \mathbb{R}_{\ge 0}$,
$$\sup_{t \in [0, T]} \left|\sum_{k=1}^{\lfloor (n+1)t \rfloor}
E[(n+1)^{-1} M_k \mid \mathcal{F}_{k-1}]\right| \xrightarrow{P} 0$$
as $n \to \infty$. -/
theorem tendstoInMeasure_sup_condExp_martingaleStep_drift (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℝ≥0) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ ⨆ t ∈ Set.Icc (0 : ℝ≥0) T,
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
          P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
            cbp.natFiltration (k - 1)] ω|)
      atTop 0 := by
  refine tendstoInMeasure_of_ae_le (g := fun _ _ ↦ (0 : ℝ)) (fun n ↦ ?_)
    (tendstoInMeasure_of_tendsto_integral_nonneg (fun _ _ ↦ le_rfl)
      (fun _ ↦ integrable_const _) (by simp))
  let K_T : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊
  have hall : ∀ k ∈ Finset.Icc 1 K_T,
      P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
        cbp.natFiltration (k - 1)] =ᵐ[P] 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsmul : (fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') =
        (1 / ((n : ℝ) + 1)) • hcrit.martingaleDiff k := by
      ext ω'; simp [smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (1 / ((n : ℝ) + 1)) (hcrit.martingaleDiff k)
        (cbp.natFiltration (k - 1)),
      hcrit.condExp_martingaleDiff_eq_zero k hk1] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hall' := (Filter.eventually_all_finset (Finset.Icc 1 K_T)).mpr hall
  filter_upwards [hall'] with ω hω
  have hzero : ∀ t : ℝ≥0,
      (⨆ (_ : t ∈ Set.Icc (0 : ℝ≥0) T),
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
          P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
            cbp.natFiltration (k - 1)] ω|) = 0 := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ≥0) T
    · rw [ciSup_pos ht]
      have hfl_le : ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ≤ K_T :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (by positivity))
      have hsum0 : ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
          P[(fun ω' ↦ (1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') |
            cbp.natFiltration (k - 1)] ω = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          hω k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans hfl_le⟩)
      rw [hsum0, abs_zero]
    · simp [ht]
  simp_rw [hzero]
  simp

/-! ### 5. Ispány–Pap Condition (ii): Riemann integral and conditional quadratic variation -/

private lemma intervalIntegrable_step_affine_piece {N : ℝ} (hN : 0 < N) (z α : ℝ) (K : ℕ)
    (a b : ℝ) :
    IntervalIntegrable (fun s ↦ (1 / N) * z + (N * s - (K : ℝ)) / N * α) volume a b := by
  have heq : (fun s ↦ (1 / N) * z + (N * s - (K : ℝ)) / N * α) =
      fun s ↦ α * s + ((1 / N) * z - (K : ℝ) / N * α) := by
    ext s; field_simp [hN.ne']; ring
  rw [heq]
  exact ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b

private lemma integral_step_affine_piece {N : ℝ} (hN : 0 < N) (z α : ℝ) (K : ℕ) (t : ℝ) :
    ∫ s in ((K : ℝ) / N)..t, ((1 / N) * z + (N * s - (K : ℝ)) / N * α) =
      (N * t - (K : ℝ)) / N ^ 2 * z + (N * t - (K : ℝ)) ^ 2 / (2 * N ^ 2) * α := by
  have hcongr : Set.EqOn (fun s ↦ (1 / N) * z + (N * s - (K : ℝ)) / N * α)
      (fun s ↦ α * s + ((1 / N) * z - (K : ℝ) / N * α)) (Set.uIcc ((K : ℝ) / N) t) := by
    intro s _; field_simp [hN.ne']; ring
  have hid : (∫ x : ℝ in ((K : ℝ) / N)..t, x) = (t ^ 2 - ((K : ℝ) / N) ^ 2) / 2 := integral_id
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add
      (f := fun s : ℝ ↦ α * s) (g := fun _ : ℝ ↦ (1 / N) * z - (K : ℝ) / N * α)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hid,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hN.ne']
  ring

private lemma integral_floor_affine_halfOpen (z : ℕ → ℝ) {N : ℝ} (hN : 0 < N) (α : ℝ) :
    ∀ K : ℕ,
      IntervalIntegrable
        (fun s ↦ (1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α)
        volume 0 ((K : ℝ) / N) ∧
      ∫ s in (0 : ℝ)..((K : ℝ) / N),
        ((1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α) =
        (1 / N ^ 2) * (∑ k ∈ Finset.range K, z k) + (K : ℝ) / (2 * N ^ 2) * α
  | 0 => by simp
  | K + 1 => by
      obtain ⟨hint_ih, heq_ih⟩ := integral_floor_affine_halfOpen z hN α K
      let a : ℝ := (K : ℝ) / N
      let b : ℝ := ((K + 1 : ℕ) : ℝ) / N
      have hab : a ≤ b := by
        dsimp only [a, b]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ K)
      have hcongr : Set.EqOn
          (fun s ↦ (1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α)
          (fun s ↦ (1 / N) * z K + (N * s - (K : ℝ)) / N * α)
          (Set.Ioo a b) := by
        intro s hs
        have hs_lo : (K : ℝ) ≤ N * s := by
          have h1 := (div_lt_iff₀ hN).mp hs.1
          linarith
        have hs_hi : N * s < (K : ℝ) + 1 := by
          have h2 := (lt_div_iff₀ hN).mp hs.2
          push_cast at h2
          linarith
        have hfl : ⌊N * s⌋₊ = K :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg K) hs_lo)).mpr ⟨hs_lo, hs_hi⟩
        simp [hfl]
      have hcongr_u : Set.EqOn
          (fun s ↦ (1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α)
          (fun s ↦ (1 / N) * z K + (N * s - (K : ℝ)) / N * α)
          (Set.uIoo a b) := by
        rwa [Set.uIoo_of_le hab]
      have hint_step : IntervalIntegrable
          (fun s ↦ (1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α)
          volume a b :=
        (intervalIntegrable_step_affine_piece hN (z K) α K a b).congr_uIoo hcongr_u.symm
      have heq_step : ∫ s in a..b,
          ((1 / N) * z ⌊N * s⌋₊ + (N * s - (⌊N * s⌋₊ : ℝ)) / N * α) =
          (1 / N ^ 2) * z K + 1 / (2 * N ^ 2) * α := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hab hcongr,
          integral_step_affine_piece hN (z K) α K b]
        have hNb : N * b - (K : ℝ) = 1 := by
          dsimp only [b]; rw [mul_div_cancel₀ _ hN.ne']; push_cast; ring
        rw [hNb]
        ring
      refine ⟨hint_ih.trans hint_step, ?_⟩
      change ∫ s in (0 : ℝ)..b, _ = _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_ih hint_step, heq_ih, heq_step,
        Finset.sum_range_succ]
      push_cast
      ring

/-- **Exact Riemann integral formula for the quadratic-variation drift integrand** (Section 3,
Condition b)): for every $n \in \mathbb{N}$ and $t \in \mathbb{R}_{\ge 0}$, writing
$N = n + 1$ and $K = \lfloor N t \rfloor$,
$$\int_0^t (\mathcal{M}_{n+1}(s) + \alpha s)^+\,\mathrm{d}s =
\frac{1}{N^2}\sum_{k=0}^{K-1} Z_k + \frac{N t - K}{N^2} Z_K +
\frac{K + (N t - K)^2}{2 N^2}\alpha.$$ -/
theorem integral_martingaleStep_add_drift (hcrit : IsCriticalCBP cbp) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ),
        max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0 =
      (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.range ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, cbp.genReal k ω) +
        (((n : ℝ) + 1) * (t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ)) /
          ((n : ℝ) + 1) ^ 2 *
          cbp.genReal ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ω +
        ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) +
          (((n : ℝ) + 1) * (t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ)) ^ 2) /
          (2 * ((n : ℝ) + 1) ^ 2) * hcrit.α := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * (t : ℝ)⌋₊
  let a : ℝ := (K : ℝ) / N
  have ha_le : a ≤ (t : ℝ) := by
    dsimp only [a, K]; rw [div_le_iff₀ hN, mul_comm]; exact Nat.floor_le (by positivity)
  have hcongr_ioo : Set.EqOn
      (fun s ↦ max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0)
      (fun s ↦ (1 / N) * cbp.genReal ⌊N * s⌋₊ ω + (N * s - (⌊N * s⌋₊ : ℝ)) / N * hcrit.α)
      (Set.Ioo (0 : ℝ) (t : ℝ)) := by
    intro s hs
    have hs_nn : 0 ≤ s := hs.1.le
    have hto : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs_nn
    change max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0 = _
    rw [hcrit.martingaleStepProcess_apply_eq n ω (Real.toNNReal s), hto]
    have hval_eq :
        (1 / N) * cbp.genReal ⌊N * s⌋₊ ω - (⌊N * s⌋₊ : ℝ) / N * hcrit.α + hcrit.α * s =
        (1 / N) * cbp.genReal ⌊N * s⌋₊ ω + (N * s - (⌊N * s⌋₊ : ℝ)) / N * hcrit.α := by
      dsimp only [N]; field_simp [hN.ne']; ring
    rw [hval_eq, max_eq_left]
    have h1 : 0 ≤ (1 / N) * cbp.genReal ⌊N * s⌋₊ ω :=
      mul_nonneg (by positivity) (cbp.genReal_nonneg _ _)
    have h2 : 0 ≤ (N * s - (⌊N * s⌋₊ : ℝ)) / N * hcrit.α := by
      refine mul_nonneg (div_nonneg ?_ hN.le) hcrit.α_pos.le
      linarith [Nat.floor_le (mul_nonneg hN.le hs_nn)]
    linarith
  obtain ⟨hint_left, heq_left⟩ :=
    integral_floor_affine_halfOpen (fun k ↦ cbp.genReal k ω) hN hcrit.α K
  have hcongr_right : Set.EqOn
      (fun s ↦ (1 / N) * cbp.genReal ⌊N * s⌋₊ ω + (N * s - (⌊N * s⌋₊ : ℝ)) / N * hcrit.α)
      (fun s ↦ (1 / N) * cbp.genReal K ω + (N * s - (K : ℝ)) / N * hcrit.α)
      (Set.Ioo a (t : ℝ)) := by
    intro s hs
    have hs_lo : (K : ℝ) ≤ N * s := by
      have h1 := (div_lt_iff₀ hN).mp hs.1; linarith
    have hs_hi : N * s < (K : ℝ) + 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs.2.le hN.le)
        (Nat.lt_floor_add_one (N * (t : ℝ)))
    have hfl : ⌊N * s⌋₊ = K :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg K) hs_lo)).mpr ⟨hs_lo, hs_hi⟩
    simp [hfl]
  have hint_right : IntervalIntegrable
      (fun s ↦ (1 / N) * cbp.genReal ⌊N * s⌋₊ ω + (N * s - (⌊N * s⌋₊ : ℝ)) / N * hcrit.α)
      volume a (t : ℝ) :=
    (intervalIntegrable_step_affine_piece hN (cbp.genReal K ω) hcrit.α K a (t : ℝ)).congr_uIoo
      (by rw [Set.uIoo_of_le ha_le]; exact hcongr_right.symm)
  rw [intervalIntegral.integral_congr_Ioo_of_le (NNReal.coe_nonneg t) hcongr_ioo,
    ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, heq_left,
    intervalIntegral.integral_congr_Ioo_of_le ha_le hcongr_right,
    integral_step_affine_piece hN (cbp.genReal K ω) hcrit.α K (t : ℝ)]
  dsimp only [N, K]
  ring

/-- **Exact sum of conditional second moments** (Section 3, Condition b)): for every
$n \in \mathbb{N}$ and $t \in \mathbb{R}_{\ge 0}$, almost surely
$$\sum_{k=1}^{\lfloor (n+1)t \rfloor} E[((n+1)^{-1} M_k)^2 \mid \mathcal{F}_{k-1}] =
\frac{m^2}{(n+1)^2}\sum_{k=1}^{\lfloor (n+1)t \rfloor}\nu^2(Z_{k-1}) +
\frac{\lfloor (n+1)t \rfloor \alpha \sigma^2}{(n+1)^2 m} +
\frac{\sigma^2}{(n+1)^2 m}\sum_{k=0}^{\lfloor (n+1)t \rfloor - 1} Z_k.$$ -/
theorem sum_condExp_martingaleStep_sq_eq (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
      P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
        cbp.natFiltration (k - 1)] ω =
      (cbp.offspringMean ^ 2 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
            cbp.controlVar (cbp.gen (k - 1) ω)) +
        (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) * hcrit.α * cbp.offspringVar /
          (((n : ℝ) + 1) ^ 2 * cbp.offspringMean) +
        (cbp.offspringVar / (((n : ℝ) + 1) ^ 2 * cbp.offspringMean)) *
          (∑ k ∈ Finset.range ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, cbp.genReal k ω) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * (t : ℝ)⌋₊
  have hall : ∀ k ∈ Finset.Icc 1 K,
      P[(fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) | cbp.natFiltration (k - 1)] =ᵐ[P]
        fun ω ↦ (1 / N ^ 2) * (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsq_eq : (fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) =
        (1 / N ^ 2) • fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 := by
      ext ω'; simp only [Pi.smul_apply, smul_eq_mul, one_div]; rw [mul_pow, inv_pow]
    rw [hsq_eq]
    filter_upwards [condExp_smul (1 / N ^ 2) (fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2)
        (cbp.natFiltration (k - 1)),
      hcrit.condExp_martingaleDiff_sq_eq k hk1] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hall' := (Filter.eventually_all_finset (Finset.Icc 1 K)).mpr hall
  filter_upwards [hall'] with ω hω
  rw [Finset.sum_congr rfl hω, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h_sum_ε : ∑ k ∈ Finset.Icc 1 K, cbp.controlMean (cbp.gen (k - 1) ω) =
      cbp.offspringMean⁻¹ *
        ((∑ k ∈ Finset.range K, cbp.genReal k ω) + (K : ℝ) * hcrit.α) := by
    have hterm : ∀ k ∈ Finset.Icc 1 K, cbp.controlMean (cbp.gen (k - 1) ω) =
        cbp.offspringMean⁻¹ * (cbp.genReal (k - 1) ω + hcrit.α) := fun k _ ↦ by
      rw [hcrit.controlMean_eq, genReal_def]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hshift : ∑ k ∈ Finset.Icc 1 K, cbp.genReal (k - 1) ω =
        ∑ k ∈ Finset.range K, cbp.genReal k ω := by
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel r 1⟩
      · intro _ _; rfl
    rw [hshift]
  rw [h_sum_ε]
  dsimp only [N, K]
  field_simp [hN.ne', hcrit.offspringMean_pos.ne']
  ring

/-- **Equation (12)**: the expected supremum over $t \in [0, T]$ of
$(n+1)^{-2} Z_{\lfloor (n+1)t \rfloor}$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_expectation_sup_rescaled_div_sq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (cbp.genReal 0 ω +
          (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
          (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) ∂P) atTop (𝓝 0) := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hM2_le⟩ := hcrit.integral_martingaleDiff_sq_le
  let C : ℝ := Real.sqrt (M₁ + M₂)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have h_abs_le : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, |hcrit.martingaleDiff j ω| ∂P ≤ C * Real.sqrt (j : ℝ) := by
    intro j hj
    have hsq_nn : ∀ ω, 0 ≤ (hcrit.martingaleDiff j ω) ^ 2 := fun _ ↦ sq_nonneg _
    have hsq_int : Integrable (fun ω ↦ (hcrit.martingaleDiff j ω) ^ 2) P :=
      (hcrit.memLp_martingaleDiff j).integrable_sq
    obtain ⟨_, hfrac⟩ := integral_rpow_le_rpow_integral
      ((hcrit.measurable_martingaleDiff j).pow_const 2) hsq_nn hsq_int
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have habs_eq : (fun ω ↦ |hcrit.martingaleDiff j ω|) =
        fun ω ↦ ((hcrit.martingaleDiff j ω) ^ 2) ^ (1 / 2 : ℝ) := by
      ext ω; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [← Real.sqrt_eq_rpow] at hfrac
    have h_int_eq : ∫ ω, |hcrit.martingaleDiff j ω| ∂P =
        ∫ ω, ((hcrit.martingaleDiff j ω) ^ 2) ^ (1 / 2 : ℝ) ∂P := by
      rw [habs_eq]
    rw [h_int_eq]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hsub1 : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      rw [Nat.cast_sub hj]; linarith
    have h_m2 : ∫ ω, (hcrit.martingaleDiff j ω) ^ 2 ∂P ≤ (M₁ + M₂) * (j : ℝ) := by
      calc ∫ ω, (hcrit.martingaleDiff j ω) ^ 2 ∂P
          ≤ M₁ + M₂ * ((j - 1 : ℕ) : ℝ) := hM2_le j hj
        _ ≤ M₁ * (j : ℝ) + M₂ * (j : ℝ) := by nlinarith
        _ = (M₁ + M₂) * (j : ℝ) := by ring
    calc ∫ ω, ((hcrit.martingaleDiff j ω) ^ 2) ^ (1 / 2 : ℝ) ∂P
        ≤ Real.sqrt (∫ ω, (hcrit.martingaleDiff j ω) ^ 2 ∂P) := hfrac
      _ ≤ Real.sqrt ((M₁ + M₂) * (j : ℝ)) := Real.sqrt_le_sqrt h_m2
      _ = C * Real.sqrt (j : ℝ) := Real.sqrt_mul (by linarith) (j : ℝ)
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  have hez0_nn : 0 ≤ ez0 := integral_nonneg fun _ ↦ cbp.genReal_nonneg 0 _
  let B : ℕ → ℝ := fun n ↦
    ez0 / ((n : ℝ) + 1) ^ 2 +
      C * T * Real.sqrt T * (1 / Real.sqrt ((n : ℝ) + 1)) +
      T * hcrit.α * (1 / ((n : ℝ) + 1))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ez0 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hm : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have heq : (fun n : ℕ ↦ ez0 / ((n : ℝ) + 1) ^ 2) =
          fun n : ℕ ↦ ez0 * ((1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) := by
        ext n; rw [one_div, ← sq, inv_pow, ← div_eq_mul_inv]
      rw [heq]
      simpa using tendsto_const_nhds.mul hm
    have h2 : Tendsto (fun n : ℕ ↦ C * T * Real.sqrt T * (1 / Real.sqrt ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) =
            fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1)) := by
          ext n; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        rw [heq, ← Real.sqrt_zero]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.mul hsqrt
    have h3 : Tendsto (fun n : ℕ ↦ T * hcrit.α * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [B] using (h1.add h2).add h3
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ by
      refine mul_nonneg (by positivity) ?_
      have h1 := cbp.genReal_nonneg 0 ω
      have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h3 : 0 ≤ (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α :=
        mul_nonneg (Nat.cast_nonneg _) hcrit.α_pos.le
      linarith)
    (fun n ↦ ?_) hB_lim
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * T⌋₊
  have hK_le : (K : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
  have hint_0 : Integrable (cbp.genReal 0) P := (hcrit.memLp_genReal 0).integrable one_le_two
  have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 K, |hcrit.martingaleDiff j ω|) P :=
    integrable_finsetSum _ fun j _ ↦ ((hcrit.memLp_martingaleDiff j).integrable one_le_two).abs
  rw [integral_const_mul]
  have hint_split : ∫ ω, (cbp.genReal 0 ω +
      (∑ j ∈ Finset.Icc 1 K, |hcrit.martingaleDiff j ω|) + (K : ℝ) * hcrit.α) ∂P =
      (∫ ω, cbp.genReal 0 ω ∂P) +
        (∑ j ∈ Finset.Icc 1 K, ∫ ω, |hcrit.martingaleDiff j ω| ∂P) + (K : ℝ) * hcrit.α := by
    refine (integral_add (hint_0.add hint_sum) (integrable_const _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hint_0 hint_sum,
      integral_finsetSum _ fun j _ ↦ ((hcrit.memLp_martingaleDiff j).integrable one_le_two).abs,
      integral_const, probReal_univ, one_smul]
  change (1 / N ^ 2) * ∫ ω, (cbp.genReal 0 ω +
      (∑ j ∈ Finset.Icc 1 K, |hcrit.martingaleDiff j ω|) + (K : ℝ) * hcrit.α) ∂P ≤ B n
  rw [hint_split]
  have h_sum_le : ∑ j ∈ Finset.Icc 1 K, ∫ ω, |hcrit.martingaleDiff j ω| ∂P ≤
      C * (K : ℝ) * Real.sqrt (K : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 K, ∫ ω, |hcrit.martingaleDiff j ω| ∂P
        ≤ ∑ j ∈ Finset.Icc 1 K, C * Real.sqrt (j : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ h_abs_le j (Finset.mem_Icc.mp hj).1
      _ ≤ ∑ _ ∈ Finset.Icc 1 K, C * Real.sqrt (K : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)) hC_nn
      _ = C * (K : ℝ) * Real.sqrt (K : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have h_sqrt_K : Real.sqrt (K : ℝ) ≤ Real.sqrt N * Real.sqrt T := by
    rw [← Real.sqrt_mul hN.le]; exact Real.sqrt_le_sqrt hK_le
  have h_prod_K : C * (K : ℝ) * Real.sqrt (K : ℝ) ≤
      C * T * Real.sqrt T * (N * Real.sqrt N) := by
    calc C * (K : ℝ) * Real.sqrt (K : ℝ)
        ≤ C * (N * T) * (Real.sqrt N * Real.sqrt T) := by
          gcongr
      _ = C * T * Real.sqrt T * (N * Real.sqrt N) := by ring
  have h_div_sqrt : (N * Real.sqrt N) / N ^ 2 = 1 / Real.sqrt N := by
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    calc (N * Real.sqrt N) / N ^ 2
        = (N * Real.sqrt N) / (N * (Real.sqrt N * Real.sqrt N)) := by rw [hsq, sq]
      _ = 1 / Real.sqrt N := by field_simp [hN.ne', (Real.sqrt_pos.mpr hN).ne']
  have hα_nn : 0 ≤ hcrit.α := hcrit.α_pos.le
  dsimp only [B, ez0]
  calc (1 / N ^ 2) *
      ((∫ ω, cbp.genReal 0 ω ∂P) +
        (∑ j ∈ Finset.Icc 1 K, ∫ ω, |hcrit.martingaleDiff j ω| ∂P) + (K : ℝ) * hcrit.α)
      ≤ (1 / N ^ 2) *
          ((∫ ω, cbp.genReal 0 ω ∂P) +
            C * T * Real.sqrt T * (N * Real.sqrt N) + (N * T) * hcrit.α) := by
        gcongr
        exact h_sum_le.trans h_prod_K
    _ = (∫ ω, cbp.genReal 0 ω ∂P) / N ^ 2 +
          C * T * Real.sqrt T * ((N * Real.sqrt N) / N ^ 2) +
          T * hcrit.α * (1 / N) := by
        field_simp [hN.ne']
    _ = (∫ ω, cbp.genReal 0 ω ∂P) / N ^ 2 +
          C * T * Real.sqrt T * (1 / Real.sqrt N) +
          T * hcrit.α * (1 / N) := by rw [h_div_sqrt]

/-- **Equations (13)–(14)**: under hypothesis (A2)
($\beta < 1$), $E\left[\frac{1}{(n+1)^2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} \nu^2(Z_{k-1})\right]
\to 0$ as $n \to \infty$. -/
theorem tendsto_expectation_sum_controlVar_div_sq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := hcrit.exists_controlVar_le_rpow
  let βp : ℝ := max hcrit.β 0
  have hβp_nn : 0 ≤ βp := le_max_right _ _
  have hβp_lt : βp < 1 := max_lt hcrit.β_lt_one zero_lt_one
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  have hez0_nn : 0 ≤ ez0 := integral_nonneg fun _ ↦ cbp.genReal_nonneg 0 _
  let A : ℝ := C * (ez0 + hcrit.α) ^ βp
  have hA_nn : 0 ≤ A := mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith [hcrit.α_pos]) _)
  have h_term_le : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P ≤
        cbp.controlVar 0 + A * (k : ℝ) ^ βp := by
    intro k hk
    obtain ⟨hint_rpow, hfrac⟩ := integral_rpow_le_rpow_integral
      (cbp.measurable_genReal (k - 1)) (cbp.genReal_nonneg (k - 1))
      ((hcrit.memLp_genReal (k - 1)).integrable one_le_two) hβp_nn hβp_lt
    have hpt : ∀ ω, cbp.controlVar (cbp.gen (k - 1) ω) ≤
        cbp.controlVar 0 + C * (cbp.genReal (k - 1) ω) ^ βp := by
      intro ω
      rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
      · simp only [h0, genReal_def, Nat.cast_zero]
        have hnn : 0 ≤ C * (0 : ℝ) ^ βp := mul_nonneg hC_pos.le (Real.rpow_nonneg le_rfl _)
        linarith
      · have hz1 : 1 ≤ cbp.gen (k - 1) ω := Nat.one_le_iff_ne_zero.mpr hne
        have hz1_r : (1 : ℝ) ≤ cbp.genReal (k - 1) ω := Nat.one_le_cast.mpr hz1
        have h1 := hC (cbp.gen (k - 1) ω) hz1
        have h2 : (cbp.genReal (k - 1) ω) ^ hcrit.β ≤ (cbp.genReal (k - 1) ω) ^ βp :=
          Real.rpow_le_rpow_of_exponent_le hz1_r (le_max_left _ _)
        rw [← genReal_def] at h1
        have h3 : C * (cbp.genReal (k - 1) ω) ^ hcrit.β ≤ C * (cbp.genReal (k - 1) ω) ^ βp :=
          mul_le_mul_of_nonneg_left h2 hC_pos.le
        linarith [cbp.controlVar_nonneg 0]
    have hint_ν : Integrable (fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω)) P := by
      obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
      refine Integrable.mono'
        ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
          (integrable_const (cbp.controlVar 0)))
        ((measurable_from_top : Measurable cbp.controlVar).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
      simp only [Pi.add_apply]
      rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
      · simp [h0, genReal_def]
      · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
        rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
    have hmean_le : ∫ ω, cbp.genReal (k - 1) ω ∂P ≤ (ez0 + hcrit.α) * (k : ℝ) := by
      rw [hcrit.integral_genReal_eq (k - 1)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hsub1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [Nat.cast_sub hk]; linarith
      dsimp only [ez0]
      nlinarith [hcrit.α_pos]
    have hrpow_le : (∫ ω, cbp.genReal (k - 1) ω ∂P) ^ βp ≤
        (ez0 + hcrit.α) ^ βp * (k : ℝ) ^ βp := by
      calc (∫ ω, cbp.genReal (k - 1) ω ∂P) ^ βp
          ≤ ((ez0 + hcrit.α) * (k : ℝ)) ^ βp :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ cbp.genReal_nonneg _ _) hmean_le hβp_nn
        _ = (ez0 + hcrit.α) ^ βp * (k : ℝ) ^ βp :=
            Real.mul_rpow (by linarith [hcrit.α_pos]) (Nat.cast_nonneg k)
    calc ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P
        ≤ ∫ ω, (cbp.controlVar 0 + C * (cbp.genReal (k - 1) ω) ^ βp) ∂P :=
          integral_mono hint_ν ((integrable_const _).add (hint_rpow.const_mul C)) hpt
      _ = cbp.controlVar 0 + C * ∫ ω, (cbp.genReal (k - 1) ω) ^ βp ∂P := by
          rw [integral_add (integrable_const _) (hint_rpow.const_mul C), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ cbp.controlVar 0 + C * ((ez0 + hcrit.α) ^ βp * (k : ℝ) ^ βp) := by
          gcongr; exact hfrac.trans hrpow_le
      _ = cbp.controlVar 0 + A * (k : ℝ) ^ βp := by dsimp only [A]; ring
  let B : ℕ → ℝ := fun n ↦
    cbp.controlVar 0 * T * (1 / ((n : ℝ) + 1)) +
      A * T ^ (1 + βp) * ((1 / ((n : ℝ) + 1)) ^ (1 - βp))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ cbp.controlVar 0 * T * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ A * T ^ (1 + βp) * ((1 / ((n : ℝ) + 1)) ^ (1 - βp)))
        atTop (𝓝 0) := by
      have hrp : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (1 - βp)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (1 - βp) = 0 := Real.zero_rpow (sub_pos.mpr hβp_lt).ne'
        rw [← h0]
        exact (Real.continuousAt_rpow_const _ _ (Or.inr (sub_pos.mpr hβp_lt).le)).tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.mul hrp
    simpa [B] using h1.add h2
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ cbp.controlVar_nonneg _))
    (fun n ↦ ?_) hB_lim
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * T⌋₊
  have hK_le : (K : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
  have hint_k : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω)) P := by
    intro k _
    obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
    refine Integrable.mono'
      ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
        (integrable_const (cbp.controlVar 0)))
      ((measurable_from_top : Measurable cbp.controlVar).comp
        (cbp.measurable_gen (k - 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
    simp only [Pi.add_apply]
    rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
    · simp [h0, genReal_def]
    · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
      rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
  rw [integral_const_mul, integral_finsetSum _ hint_k]
  have hsum_bound : ∑ k ∈ Finset.Icc 1 K, ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P ≤
      cbp.controlVar 0 * (K : ℝ) + A * (K : ℝ) ^ (1 + βp) := by
    calc ∑ k ∈ Finset.Icc 1 K, ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P
        ≤ ∑ k ∈ Finset.Icc 1 K, (cbp.controlVar 0 + A * (k : ℝ) ^ βp) :=
          Finset.sum_le_sum fun k hk ↦ h_term_le k (Finset.mem_Icc.mp hk).1
      _ ≤ ∑ _ ∈ Finset.Icc 1 K, (cbp.controlVar 0 + A * (K : ℝ) ^ βp) :=
          Finset.sum_le_sum fun k hk ↦ by
            gcongr; exact Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      _ = cbp.controlVar 0 * (K : ℝ) + A * ((K : ℝ) * (K : ℝ) ^ βp) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ = cbp.controlVar 0 * (K : ℝ) + A * (K : ℝ) ^ (1 + βp) := by
          rw [Real.rpow_add' (Nat.cast_nonneg K) (by linarith), Real.rpow_one]
  have hK_rpow : (K : ℝ) ^ (1 + βp) ≤ N ^ (1 + βp) * T ^ (1 + βp) := by
    calc (K : ℝ) ^ (1 + βp)
        ≤ (N * T) ^ (1 + βp) := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (by linarith)
      _ = N ^ (1 + βp) * T ^ (1 + βp) := Real.mul_rpow hN.le hT
  have hN_pow : N ^ (1 + βp) / N ^ 2 = (1 / N) ^ (1 - βp) := by
    rw [one_div, Real.inv_rpow hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      ← Real.rpow_natCast N 2, ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
    congr 1; ring
  dsimp only [B]
  calc (1 / N ^ 2) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P
      ≤ (1 / N ^ 2) * (cbp.controlVar 0 * (N * T) + A * (N ^ (1 + βp) * T ^ (1 + βp))) :=
        mul_le_mul_of_nonneg_left
          (hsum_bound.trans (add_le_add (mul_le_mul_of_nonneg_left hK_le (cbp.controlVar_nonneg 0))
            (mul_le_mul_of_nonneg_left hK_rpow hA_nn)))
          (by positivity)
    _ = cbp.controlVar 0 * T * (1 / N) + A * T ^ (1 + βp) * (N ^ (1 + βp) / N ^ 2) := by
        field_simp [hN.ne']
    _ = cbp.controlVar 0 * T * (1 / N) + A * T ^ (1 + βp) * (1 / N) ^ (1 - βp) := by
        rw [hN_pow]

/-- **Ispány–Pap Condition (ii) (`b)` in Section 3)**: the supremum over $t \in [0, T]$ of the
difference between the conditional quadratic variation sum and the drift-shifted Feller diffusion
integral converges to $0$ in probability (`TendstoInMeasure`) as $n \to \infty$. -/
theorem tendstoInMeasure_condVar_sub_integral (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦
        (cbp.offspringMean ^ 2 / ((n : ℝ) + 1) ^ 2) *
            (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) +
          (cbp.offspringVar / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
            (cbp.genReal 0 ω +
              (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
              (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) +
          (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
            (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1))
      atTop 0 := by
  have h1 := (hcrit.tendsto_expectation_sum_controlVar_div_sq hT).const_mul (cbp.offspringMean ^ 2)
  rw [mul_zero] at h1
  have h2 := (hcrit.tendsto_expectation_sup_rescaled_div_sq hT).const_mul
    (cbp.offspringVar / cbp.offspringMean)
  rw [mul_zero] at h2
  have hcoeff_nn : ∀ n : ℕ, 0 ≤ cbp.offspringVar * hcrit.α /
      (cbp.offspringMean * ((n : ℝ) + 1) ^ 2) := fun n ↦
    div_nonneg (mul_nonneg cbp.offspringVar_nonneg hcrit.α_pos.le)
      (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _))
  have h3 : Tendsto (fun n : ℕ ↦
      (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
        (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1)) atTop (𝓝 0) := by
    let B3 : ℕ → ℝ := fun n ↦
      (cbp.offspringVar * hcrit.α / cbp.offspringMean) *
        (2 * T * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)))
    have hB3 : Tendsto B3 atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ 2 * T * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hb : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [B3] using tendsto_const_nhds.mul (ha.add hb)
    refine squeeze_zero (fun n ↦ mul_nonneg (hcoeff_nn n) (by positivity)) (fun n ↦ ?_) hB3
    let N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by dsimp only [N]; positivity
    have hfl : (⌊N * T⌋₊ : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
    have hcn : 0 ≤ cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2) := hcoeff_nn n
    dsimp only [B3, N] at hcn ⊢
    calc (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
          (2 * (⌊N * T⌋₊ : ℝ) + 1)
        ≤ (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) * (2 * (N * T) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hcn
      _ = (cbp.offspringVar * hcrit.α / cbp.offspringMean) *
            (2 * T * (1 / N) + (1 / N) * (1 / N)) := by
          field_simp [hN.ne', hcrit.offspringMean_pos.ne']
  refine tendstoInMeasure_of_tendsto_integral_nonneg
    (fun n ω ↦ by
      have h_a : 0 ≤ (cbp.offspringMean ^ 2 / ((n : ℝ) + 1) ^ 2) *
          ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ cbp.controlVar_nonneg _)
      have h_b : 0 ≤ (cbp.offspringVar / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
          (cbp.genReal 0 ω +
            (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
            (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) := by
        refine mul_nonneg (div_nonneg cbp.offspringVar_nonneg
          (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _))) ?_
        have := cbp.genReal_nonneg 0 ω
        have := Finset.sum_nonneg (s := Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊)
          fun j _ ↦ abs_nonneg (hcrit.martingaleDiff j ω)
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊((n : ℝ) + 1) * T⌋₊) hcrit.α_pos.le
        linarith
      have h_c : 0 ≤ (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
          (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) :=
        mul_nonneg (hcoeff_nn n) (by positivity)
      linarith)
    (fun n ↦ ?_)
    (?_)
  · obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
    have hint_ν : Integrable (fun ω ↦
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) P := by
      refine integrable_finsetSum _ fun k _ ↦ ?_
      refine Integrable.mono'
        ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
          (integrable_const (cbp.controlVar 0)))
        ((measurable_from_top : Measurable cbp.controlVar).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
      simp only [Pi.add_apply]
      rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
      · simp [h0, genReal_def]
      · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
        rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
    have hint_m : Integrable (fun ω ↦ cbp.genReal 0 ω +
        (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
        (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) P :=
      (((hcrit.memLp_genReal 0).integrable one_le_two).add
        (integrable_finsetSum _ fun j _ ↦
          ((hcrit.memLp_martingaleDiff j).integrable one_le_two).abs)).add (integrable_const _)
    exact ((hint_ν.const_mul _).add (hint_m.const_mul _)).add (integrable_const _)
  · have hlim : Tendsto (fun n : ℕ ↦
        cbp.offspringMean ^ 2 *
          (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
            ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) +
        (cbp.offspringVar / cbp.offspringMean) *
          (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
            (cbp.genReal 0 ω +
              (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
              (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) ∂P) +
        (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
          (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    refine hlim.congr fun n ↦ ?_
    obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
    have hint_ν : Integrable (fun ω ↦
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) P := by
      refine integrable_finsetSum _ fun k _ ↦ ?_
      refine Integrable.mono'
        ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
          (integrable_const (cbp.controlVar 0)))
        ((measurable_from_top : Measurable cbp.controlVar).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
      simp only [Pi.add_apply]
      rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
      · simp [h0, genReal_def]
      · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
        rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
    have hint_m : Integrable (fun ω ↦ cbp.genReal 0 ω +
        (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
        (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) P :=
      (((hcrit.memLp_genReal 0).integrable one_le_two).add
        (integrable_finsetSum _ fun j _ ↦
          ((hcrit.memLp_martingaleDiff j).integrable one_le_two).abs)).add (integrable_const _)
    calc cbp.offspringMean ^ 2 *
            (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
              ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) +
          (cbp.offspringVar / cbp.offspringMean) *
            (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
              (cbp.genReal 0 ω +
                (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
                (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) ∂P) +
          (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
            (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1)
        = (∫ ω, (cbp.offspringMean ^ 2 / ((n : ℝ) + 1) ^ 2) *
              ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) +
          (∫ ω, (cbp.offspringVar / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
              (cbp.genReal 0 ω +
                (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, |hcrit.martingaleDiff j ω|) +
                (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) * hcrit.α) ∂P) +
          (∫ ω, (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
              (2 * (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) ∂P) := by
          rw [← integral_const_mul, ← integral_const_mul,
            integral_const, probReal_univ, one_smul]
          congr 1
          · congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_) <;>
              field_simp [hcrit.offspringMean_pos.ne']
      _ = _ := by
          rw [← integral_add (hint_ν.const_mul _) (hint_m.const_mul _)]
          exact (integral_add ((hint_ν.const_mul _).add (hint_m.const_mul _))
            (integrable_const _)).symm

/-- **Ispány–Pap Condition (ii) (`b)` in Section 3)**: for every $T \in \mathbb{R}_{\ge 0}$,
$$\sup_{t \in [0, T]} \left|\sum_{k=1}^{\lfloor (n+1)t \rfloor}
E[((n+1)^{-1} M_k)^2 \mid \mathcal{F}_{k-1}] -
\int_0^t \frac{\sigma^2}{m}(\mathcal{M}_{n+1}(s) + \alpha s)^+\,\mathrm{d}s\right|
\xrightarrow{P} 0$$
as $n \to \infty$. -/
theorem tendstoInMeasure_sup_condVar_sub_integral (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (T : ℝ≥0) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ ⨆ t ∈ Set.Icc (0 : ℝ≥0) T,
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
            P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
              cbp.natFiltration (k - 1)] ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (cbp.offspringVar / cbp.offspringMean) *
              max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0|)
      atTop 0 := by
  let D : ℕ → Ω → ℝ := fun n ω ↦
    (cbp.offspringMean ^ 2 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) +
      (cbp.offspringVar / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
        (cbp.genReal 0 ω +
          (∑ j ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊, |hcrit.martingaleDiff j ω|) +
          (⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ : ℝ) * hcrit.α) +
      (cbp.offspringVar * hcrit.α / (cbp.offspringMean * ((n : ℝ) + 1) ^ 2)) *
        (2 * (⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ : ℝ) + 1)
  refine tendstoInMeasure_of_ae_le (g := D) (fun n ↦ ?_)
    (hcrit.tendstoInMeasure_condVar_sub_integral T.coe_nonneg)
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K_T : ℕ := ⌊N * (T : ℝ)⌋₊
  have hall : ∀ k ∈ Finset.Icc 1 K_T,
      P[(fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) | cbp.natFiltration (k - 1)] =ᵐ[P]
        fun ω ↦ (1 / N ^ 2) * (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsq_eq : (fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) =
        (1 / N ^ 2) • fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 := by
      ext ω'; simp only [Pi.smul_apply, smul_eq_mul, one_div]; rw [mul_pow, inv_pow]
    rw [hsq_eq]
    filter_upwards [condExp_smul (1 / N ^ 2) (fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2)
        (cbp.natFiltration (k - 1)),
      hcrit.condExp_martingaleDiff_sq_eq k hk1] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hall' := (Filter.eventually_all_finset (Finset.Icc 1 K_T)).mpr hall
  filter_upwards [hall'] with ω hω
  have hD_nn : 0 ≤ D n ω := by
    dsimp only [D]
    have h_a : 0 ≤ (cbp.offspringMean ^ 2 / N ^ 2) *
        ∑ k ∈ Finset.Icc 1 K_T, cbp.controlVar (cbp.gen (k - 1) ω) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ cbp.controlVar_nonneg _)
    have h_b : 0 ≤ (cbp.offspringVar / (cbp.offspringMean * N ^ 2)) *
        (cbp.genReal 0 ω +
          (∑ j ∈ Finset.Icc 1 K_T, |hcrit.martingaleDiff j ω|) +
          (K_T : ℝ) * hcrit.α) := by
      refine mul_nonneg (div_nonneg cbp.offspringVar_nonneg
        (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _))) ?_
      have := cbp.genReal_nonneg 0 ω
      have := Finset.sum_nonneg (s := Finset.Icc 1 K_T)
        fun j _ ↦ abs_nonneg (hcrit.martingaleDiff j ω)
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) K_T) hcrit.α_pos.le
      linarith
    have h_c : 0 ≤ (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
        (2 * (K_T : ℝ) + 1) :=
      mul_nonneg (div_nonneg (mul_nonneg cbp.offspringVar_nonneg hcrit.α_pos.le)
        (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _))) (by positivity)
    dsimp only [N, K_T] at h_a h_b h_c
    linarith
  have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
          P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
            cbp.natFiltration (k - 1)] ω -
        ∫ s in (0 : ℝ)..(t : ℝ),
          (cbp.offspringVar / cbp.offspringMean) *
            max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0| ≤
      D n ω := by
    intro t ht
    let K : ℕ := ⌊N * (t : ℝ)⌋₊
    have hK_le : K ≤ K_T :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hN.le)
    have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 K_T := Finset.Icc_subset_Icc_right hK_le
    have hsum_eq : ∑ k ∈ Finset.Icc 1 K,
        P[(fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) | cbp.natFiltration (k - 1)] ω =
        (cbp.offspringMean ^ 2 / N ^ 2) *
            (∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω)) +
          (K : ℝ) * hcrit.α * cbp.offspringVar / (N ^ 2 * cbp.offspringMean) +
          (cbp.offspringVar / (N ^ 2 * cbp.offspringMean)) *
            (∑ k ∈ Finset.range K, cbp.genReal k ω) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ hω k (hsub hk)), ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h_sum_ε : ∑ k ∈ Finset.Icc 1 K, cbp.controlMean (cbp.gen (k - 1) ω) =
          cbp.offspringMean⁻¹ *
            ((∑ k ∈ Finset.range K, cbp.genReal k ω) + (K : ℝ) * hcrit.α) := by
        have hterm : ∀ k ∈ Finset.Icc 1 K, cbp.controlMean (cbp.gen (k - 1) ω) =
            cbp.offspringMean⁻¹ * (cbp.genReal (k - 1) ω + hcrit.α) := fun k _ ↦ by
          rw [hcrit.controlMean_eq, genReal_def]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hshift : ∑ k ∈ Finset.Icc 1 K, cbp.genReal (k - 1) ω =
            ∑ k ∈ Finset.range K, cbp.genReal k ω := by
          refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h
            rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
          · intro r hr
            rw [Finset.mem_coe, Finset.mem_range] at hr
            exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel r 1⟩
          · intro _ _; rfl
        rw [hshift]
      rw [h_sum_ε]
      field_simp [hN.ne', hcrit.offspringMean_pos.ne']
      ring
    have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ),
        (cbp.offspringVar / cbp.offspringMean) *
          max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0 =
        (cbp.offspringVar / cbp.offspringMean) *
          ((1 / N ^ 2) * (∑ k ∈ Finset.range K, cbp.genReal k ω) +
            (N * (t : ℝ) - (K : ℝ)) / N ^ 2 * cbp.genReal K ω +
            ((K : ℝ) + (N * (t : ℝ) - (K : ℝ)) ^ 2) / (2 * N ^ 2) * hcrit.α) := by
      rw [intervalIntegral.integral_const_mul, hcrit.integral_martingaleStep_add_drift n ω t]
    let frac : ℝ := N * (t : ℝ) - (K : ℝ)
    have hfrac_nn : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.coe_nonneg))
    have hfrac_le : frac ≤ 1 := by
      have hlt := Nat.lt_floor_add_one (N * (t : ℝ))
      dsimp only [frac, K]; linarith
    have hdiff_eq :
        ∑ k ∈ Finset.Icc 1 K,
            P[(fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) |
              cbp.natFiltration (k - 1)] ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (cbp.offspringVar / cbp.offspringMean) *
              max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0 =
        ((cbp.offspringMean ^ 2 / N ^ 2) *
            ∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω) +
          (-(cbp.offspringVar / (cbp.offspringMean * N ^ 2)) * (frac * cbp.genReal K ω))) +
        (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
          (((K : ℝ) - frac ^ 2) / 2) := by
      rw [hsum_eq, hint_eq]
      dsimp only [frac]
      field_simp [hN.ne', hcrit.offspringMean_pos.ne']
      ring
    have hterm1 : |(cbp.offspringMean ^ 2 / N ^ 2) *
        ∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω)| ≤
        (cbp.offspringMean ^ 2 / N ^ 2) *
          ∑ k ∈ Finset.Icc 1 K_T, cbp.controlVar (cbp.gen (k - 1) ω) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ cbp.controlVar_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ cbp.controlVar_nonneg _)
        (by positivity)
    have hZK_le : cbp.genReal K ω ≤
        cbp.genReal 0 ω + (∑ j ∈ Finset.Icc 1 K_T, |hcrit.martingaleDiff j ω|) +
          (K_T : ℝ) * hcrit.α := by
      have htel := hcrit.genReal_zero_add_sum_martingaleDiff ω K
      have hsum_abs : ∑ j ∈ Finset.Icc 1 K, hcrit.martingaleDiff j ω ≤
          ∑ j ∈ Finset.Icc 1 K_T, |hcrit.martingaleDiff j ω| :=
        (Finset.sum_le_sum fun j _ ↦ le_abs_self _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
      have hK_alpha : (K : ℝ) * hcrit.α ≤ (K_T : ℝ) * hcrit.α :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK_le) hcrit.α_pos.le
      linarith
    have hterm2 : |-(cbp.offspringVar / (cbp.offspringMean * N ^ 2)) *
        (frac * cbp.genReal K ω)| ≤
        (cbp.offspringVar / (cbp.offspringMean * N ^ 2)) *
          (cbp.genReal 0 ω + (∑ j ∈ Finset.Icc 1 K_T, |hcrit.martingaleDiff j ω|) +
            (K_T : ℝ) * hcrit.α) := by
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg
        (div_nonneg cbp.offspringVar_nonneg (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _)))
        (mul_nonneg hfrac_nn (cbp.genReal_nonneg K ω)))]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg cbp.offspringVar_nonneg (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _)))
      calc frac * cbp.genReal K ω
          ≤ 1 * cbp.genReal K ω := mul_le_mul_of_nonneg_right hfrac_le (cbp.genReal_nonneg K ω)
        _ = cbp.genReal K ω := one_mul _
        _ ≤ _ := hZK_le
    have hterm3 : |(cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
        (((K : ℝ) - frac ^ 2) / 2)| ≤
        (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) * (2 * (K_T : ℝ) + 1) := by
      have hcoeff : 0 ≤ cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2) :=
        div_nonneg (mul_nonneg cbp.offspringVar_nonneg hcrit.α_pos.le)
          (mul_nonneg hcrit.offspringMean_pos.le (sq_nonneg _))
      rw [abs_mul, abs_of_nonneg hcoeff]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff
      have hK_r : (K : ℝ) ≤ (K_T : ℝ) := Nat.cast_le.mpr hK_le
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hfrac_sq : frac ^ 2 ≤ 1 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg frac]
    change |∑ k ∈ Finset.Icc 1 K,
        P[(fun ω' ↦ ((1 / N) * hcrit.martingaleDiff k ω') ^ 2) |
          cbp.natFiltration (k - 1)] ω -
      ∫ s in (0 : ℝ)..(t : ℝ),
        (cbp.offspringVar / cbp.offspringMean) *
          max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0| ≤ D n ω
    rw [hdiff_eq]
    calc |((cbp.offspringMean ^ 2 / N ^ 2) *
              ∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω) +
            -(cbp.offspringVar / (cbp.offspringMean * N ^ 2)) * (frac * cbp.genReal K ω)) +
          (cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
            (((K : ℝ) - frac ^ 2) / 2)|
        ≤ |(cbp.offspringMean ^ 2 / N ^ 2) *
              ∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω) +
            -(cbp.offspringVar / (cbp.offspringMean * N ^ 2)) * (frac * cbp.genReal K ω)| +
          |(cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
            (((K : ℝ) - frac ^ 2) / 2)| := abs_add_le _ _
      _ ≤ |(cbp.offspringMean ^ 2 / N ^ 2) *
              ∑ k ∈ Finset.Icc 1 K, cbp.controlVar (cbp.gen (k - 1) ω)| +
          |-(cbp.offspringVar / (cbp.offspringMean * N ^ 2)) * (frac * cbp.genReal K ω)| +
          |(cbp.offspringVar * hcrit.α / (cbp.offspringMean * N ^ 2)) *
            (((K : ℝ) - frac ^ 2) / 2)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ D n ω := by
          dsimp only [D, N, K_T] at hterm1 hterm2 hterm3 ⊢
          linarith
  have hinner_bounds : ∀ t : ℝ≥0,
      0 ≤ (⨆ (_ : t ∈ Set.Icc (0 : ℝ≥0) T),
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
            P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
              cbp.natFiltration (k - 1)] ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (cbp.offspringVar / cbp.offspringMean) *
              max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0|) ∧
      (⨆ (_ : t ∈ Set.Icc (0 : ℝ≥0) T),
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
            P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
              cbp.natFiltration (k - 1)] ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (cbp.offspringVar / cbp.offspringMean) *
              max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0|) ≤
      D n ω := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ≥0) T
    · rw [ciSup_pos ht]
      exact ⟨abs_nonneg _, hpt_le t ht⟩
    · simp [ht, hD_nn]
  have hbdd : BddAbove (Set.range fun t : ℝ≥0 ↦
      ⨆ (_ : t ∈ Set.Icc (0 : ℝ≥0) T),
        |∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊,
            P[(fun ω' ↦ ((1 / ((n : ℝ) + 1)) * hcrit.martingaleDiff k ω') ^ 2) |
              cbp.natFiltration (k - 1)] ω -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (cbp.offspringVar / cbp.offspringMean) *
              max (hcrit.martingaleStepProcess n ω (Real.toNNReal s) + hcrit.α * s) 0|) :=
    ⟨D n ω, by rintro _ ⟨t, rfl⟩; exact (hinner_bounds t).2⟩
  exact ⟨le_ciSup_of_le hbdd 0 (hinner_bounds 0).1, ciSup_le fun t ↦ (hinner_bounds t).2⟩

end IsCriticalCBP

end Papers.arxiv_2112_09887

