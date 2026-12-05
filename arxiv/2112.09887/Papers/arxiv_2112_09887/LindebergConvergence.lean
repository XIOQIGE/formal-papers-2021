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

public import Papers.arxiv_2112_09887.LindebergBounds

import Mathlib.Probability.Independence.Integration

/-!
# $L^1(P)$ and In-Probability Convergence for Ispány–Pap Condition (iii) (`c.1)`, `c.2)`, `c)`)

This module combines the pointwise upper bounds on $A_{n+1,k}(z)$, $B_{n+1,k}(z)$, and
$G_{n+1,k}(z)$ from `LindebergBounds` with the moment growth estimates of Proposition 2.1
(`CriticalMoments`) and dominated convergence (`LindebergCondition`) to prove the $L^1(P)$ and
in-probability (`TendstoInMeasure`) convergence of the truncated martingale-difference sums in
Section 3 (`c.1)`, `c.2)`, `c)`, eqs. `\label{eq:conv1}`) of González,
Martín-Chávez, and del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_09887.IsCriticalCBP.exists_quadratic_bound_integral_controlSq`:
  $E[\nu^2(Z_{k-1}) + \varepsilon(Z_{k-1})^2] \le C_3 k^2$ for all $k \ge 1$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergDiagTerm_sum`:
  equations (15)–(16), $L^1(P)$ convergence of
  $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} A_{n+1,k}(Z_{k-1})$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergOffDiagTerm_sum`:
  $L^1(P)$ convergence of $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} |B_{n+1,k}(Z_{k-1})|$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergControlTailTerm_sum`:
  $L^1(P)$ convergence of $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} G_{n+1,k}(Z_{k-1})$
  (substep `c.2)`).
* `Papers.arxiv_2112_09887.IsCriticalCBP.condExp_randomCenteredOffspringSum_sq_indicator_eq` and
  `Papers.arxiv_2112_09887.IsCriticalCBP.condExp_randomCenteredOffspringSum_sq_controlTail_eq`:
  conditional expectation identities for `c.1)` and `c.2)`.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_martingaleDiff_sq_indicator` and
  `Papers.arxiv_2112_09887.IsCriticalCBP.tendstoInMeasure_lindebergCondition`:
  full $L^1(P)$ and in-probability verification of Ispány–Pap Condition (iii) (`c)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 3, eqs. (15)–(16), substep `c.1)` (`F_{n,k}`,
  `A_{n,k}`, `B_{n,k}`), substep `c.2)` (`G_{n,k}`), and full Condition `c)`: all declarations in
  this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

private lemma integrable_controlVar_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω)) P := by
  obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
  have hint_z := (hcrit.memLp_genReal (k - 1)).integrable one_le_two
  refine Integrable.mono' ((hint_z.const_mul C₁).add (integrable_const (cbp.controlVar 0)))
    ((measurable_from_top : Measurable cbp.controlVar).comp
      (cbp.measurable_gen (k - 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
  simp only [Pi.add_apply]
  rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
  · simp [h0, genReal_def]
  · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]

private lemma integrable_controlMean_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω)) P := by
  have hint_z := (hcrit.memLp_genReal (k - 1)).integrable one_le_two
  have heq : (fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω)) =
      fun ω ↦ cbp.offspringMean⁻¹ * (cbp.genReal (k - 1) ω + hcrit.α) := by
    ext ω; rw [hcrit.controlMean_eq, genReal_def]; ring
  rw [heq]; exact (hint_z.add (integrable_const _)).const_mul _

private lemma integrable_controlMean_sq_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun ω ↦ (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) P := by
  have hint_z := (hcrit.memLp_genReal (k - 1)).integrable one_le_two
  have hint_z2 := (hcrit.memLp_genReal (k - 1)).integrable_sq
  have heq : (fun ω ↦ (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) =
      fun ω ↦ cbp.offspringMean⁻¹ ^ 2 *
        ((cbp.genReal (k - 1) ω) ^ 2 + 2 * hcrit.α * cbp.genReal (k - 1) ω + hcrit.α ^ 2) := by
    ext ω; rw [hcrit.controlMean_eq, genReal_def]; ring
  rw [heq]; exact ((hint_z2.add (hint_z.const_mul _)).add (integrable_const _)).const_mul _

private lemma integrable_sqrt_control_prod (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun ω ↦
      Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
        Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω))) P := by
  have hint_ν := hcrit.integrable_controlVar_gen_pred k
  have hint_ε2 := hcrit.integrable_controlMean_sq_gen_pred k
  refine Integrable.mono' (((hint_ν.add hint_ε2).add hint_ν).const_mul (1 / 2 : ℝ))
    ((((measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen (k - 1))).add
        (((measurable_from_top : Measurable cbp.controlMean).comp
          (cbp.measurable_gen (k - 1))).pow_const 2)).sqrt.mul
      (((measurable_from_top : Measurable cbp.controlVar).comp
        (cbp.measurable_gen (k - 1))).sqrt)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp only [Pi.add_apply]
  have hsq1 : Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
      (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ 2 =
      cbp.controlVar (cbp.gen (k - 1) ω) + (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 :=
    Real.sq_sqrt (add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _))
  have hsq2 : Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)) ^ 2 =
      cbp.controlVar (cbp.gen (k - 1) ω) :=
    Real.sq_sqrt (cbp.controlVar_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
    (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) - Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)))]

private lemma rpow_five_halves_div_cube_eq_one_div_sqrt {N : ℝ} (hN : 0 < N) :
    N ^ (5 / 2 : ℝ) / (N ^ 2 * N) = 1 / Real.sqrt N := by
  have hN3 : N ^ 2 * N = N ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast N 2]
    conv_lhs => rhs; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    norm_num
  calc N ^ (5 / 2 : ℝ) / (N ^ 2 * N)
      = N ^ (5 / 2 : ℝ) * (N ^ (3 : ℝ))⁻¹ := by rw [hN3, div_eq_mul_inv]
    _ = N ^ (5 / 2 : ℝ) * N ^ (-(3 : ℝ)) := by rw [← Real.rpow_neg hN.le]
    _ = N ^ (5 / 2 + -(3 : ℝ)) := by rw [← Real.rpow_add hN]
    _ = N ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
    _ = (N ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hN.le _
    _ = 1 / Real.sqrt N := by rw [Real.sqrt_eq_rpow, one_div]; norm_num

private lemma tendsto_scaled_sum_Icc_zero {T : ℝ}
    (f : ℕ → ℕ → Ω → ℝ) (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hf_nn : ∀ (n : ℕ) (k : ℕ) (ω : Ω), 0 ≤ f n k ω)
    (hf_int : ∀ (n : ℕ) (k : ℕ), k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊ → Integrable (f n k) P)
    (hf_bound : ∀ n : ℕ,
      (1 / ((n : ℝ) + 1) ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, ∫ ω, f n k ω ∂P ≤ B n) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, f n k ω) ∂P)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hf_nn n k ω))
    (fun n ↦ ?_) hB
  rw [integral_const_mul, integral_finsetSum _ (hf_int n)]
  exact hf_bound n

/-- Quadratic upper bound on $E[\nu^2(Z_{k-1}) + \varepsilon(Z_{k-1})^2]$ for $k \ge 1$ under
hypotheses (A1) and (A2) and Proposition 2.1. -/
theorem exists_quadratic_bound_integral_controlSq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P ≤ C₃ * (k : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hcrit.exists_controlVar_le_linear
  obtain ⟨C₂', hC₂'_ev⟩ := hcrit.isBigO_integral_genReal_sq.bound
  rw [eventually_atTop] at hC₂'_ev
  obtain ⟨K₀, hK₀⟩ := hC₂'_ev
  have hterm_nn : ∀ i : ℕ, 0 ≤ ∫ ω, (cbp.genReal i ω) ^ 2 ∂P :=
    fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let C₂ : ℝ := |C₂'| + (∑ j ∈ Finset.range (K₀ + 1), ∫ ω, (cbp.genReal j ω) ^ 2 ∂P) + 1
  have hC₂_pos : 0 < C₂ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (K₀ + 1), ∫ ω, (cbp.genReal j ω) ^ 2 ∂P :=
      Finset.sum_nonneg fun j _ ↦ hterm_nn j
    have habs_nn : 0 ≤ |C₂'| := abs_nonneg _
    dsimp only [C₂]; linarith
  have hC₂_zero : ∫ ω, (cbp.genReal 0 ω) ^ 2 ∂P ≤ C₂ := by
    have hmem : 0 ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K₀)
    have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) hmem
    have habs_nn : 0 ≤ |C₂'| := abs_nonneg _
    dsimp only [C₂]; linarith
  have hC₂ : ∀ j : ℕ, 1 ≤ j → ∫ ω, (cbp.genReal j ω) ^ 2 ∂P ≤ C₂ * (j : ℝ) ^ 2 := by
    intro j hj
    have hj_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      nlinarith
    by_cases hjK : j < K₀ + 1
    · have hmem : j ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr hjK
      have hle := Finset.single_le_sum (fun i _ ↦ hterm_nn i) hmem
      have habs_nn : 0 ≤ |C₂'| := abs_nonneg _
      have hle_C₂ : ∫ ω, (cbp.genReal j ω) ^ 2 ∂P ≤ C₂ := by dsimp only [C₂]; linarith
      exact hle_C₂.trans (le_mul_of_one_le_right hC₂_pos.le hj_sq)
    · have hge : K₀ ≤ j := by omega
      have hb := hK₀ j hge
      rw [Real.norm_of_nonneg (hterm_nn j), Real.norm_of_nonneg (sq_nonneg _)] at hb
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (K₀ + 1), ∫ ω, (cbp.genReal i ω) ^ 2 ∂P :=
        Finset.sum_nonneg fun i _ ↦ hterm_nn i
      have hC_le : C₂' ≤ C₂ := by
        have habs : C₂' ≤ |C₂'| := le_abs_self C₂'
        dsimp only [C₂]; linarith
      exact hb.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  have hez0_nn : 0 ≤ ez0 := integral_nonneg fun _ ↦ cbp.genReal_nonneg 0 _
  let C₃ : ℝ := cbp.controlVar 0 + C₁ * (ez0 + hcrit.α) +
    2 * cbp.offspringMean⁻¹ ^ 2 * (C₂ + hcrit.α ^ 2) + 1
  have hC₃_pos : 0 < C₃ := by
    have h1 : 0 ≤ cbp.controlVar 0 := cbp.controlVar_nonneg 0
    have h2 : 0 ≤ C₁ * (ez0 + hcrit.α) := mul_nonneg hC₁_pos.le (add_nonneg hez0_nn hcrit.α_pos.le)
    have h3 : 0 ≤ 2 * cbp.offspringMean⁻¹ ^ 2 * (C₂ + hcrit.α ^ 2) := by positivity
    dsimp only [C₃]; linarith
  refine ⟨C₃, hC₃_pos, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hint_z : Integrable (cbp.genReal (k - 1)) P :=
    (hcrit.memLp_genReal (k - 1)).integrable one_le_two
  have hint_z2 : Integrable (fun ω ↦ (cbp.genReal (k - 1) ω) ^ 2) P :=
    (hcrit.memLp_genReal (k - 1)).integrable_sq
  have hint_ν := hcrit.integrable_controlVar_gen_pred k
  have hint_ε2 := hcrit.integrable_controlMean_sq_gen_pred k
  have hpt : ∀ ω, cbp.controlVar (cbp.gen (k - 1) ω) +
      (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 ≤
      cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω +
        2 * cbp.offspringMean⁻¹ ^ 2 * ((cbp.genReal (k - 1) ω) ^ 2 + hcrit.α ^ 2) := by
    intro ω
    have h1 : cbp.controlVar (cbp.gen (k - 1) ω) ≤
        cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω := by
      rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
      · simp [h0, genReal_def]
      · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
        rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
    have h2 : (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 ≤
        2 * cbp.offspringMean⁻¹ ^ 2 * ((cbp.genReal (k - 1) ω) ^ 2 + hcrit.α ^ 2) := by
      rw [hcrit.controlMean_eq, genReal_def]
      have hnonneg : 0 ≤ ((cbp.gen (k - 1) ω : ℝ) - hcrit.α) ^ 2 := sq_nonneg _
      have hμ : 0 ≤ cbp.offspringMean⁻¹ ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hmean_le : ∫ ω, cbp.genReal (k - 1) ω ∂P ≤ (ez0 + hcrit.α) * (k : ℝ) ^ 2 := by
    rw [hcrit.integral_genReal_eq (k - 1)]
    have hsub1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [Nat.cast_sub hk]; linarith
    dsimp only [ez0]
    nlinarith [hcrit.α_pos]
  have hsq_le : ∫ ω, (cbp.genReal (k - 1) ω) ^ 2 ∂P ≤ C₂ * (k : ℝ) ^ 2 := by
    rcases eq_or_ne (k - 1) 0 with hk0 | hkne
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      simpa using hC₂_zero
    · have h1 := hC₂ (k - 1) (Nat.one_le_iff_ne_zero.mpr hkne)
      have hsub1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [Nat.cast_sub hk]; linarith
      have hsub_sq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
      exact h1.trans (mul_le_mul_of_nonneg_left hsub_sq hC₂_pos.le)
  have hint_rhs : Integrable (fun ω ↦ cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω +
      2 * cbp.offspringMean⁻¹ ^ 2 * ((cbp.genReal (k - 1) ω) ^ 2 + hcrit.α ^ 2)) P :=
    ((integrable_const _).add (hint_z.const_mul _)).add
      ((hint_z2.add (integrable_const _)).const_mul _)
  calc ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P
      ≤ ∫ ω, (cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω +
          2 * cbp.offspringMean⁻¹ ^ 2 * ((cbp.genReal (k - 1) ω) ^ 2 + hcrit.α ^ 2)) ∂P :=
        integral_mono (hint_ν.add hint_ε2) hint_rhs hpt
    _ = cbp.controlVar 0 + C₁ * (∫ ω, cbp.genReal (k - 1) ω ∂P) +
          2 * cbp.offspringMean⁻¹ ^ 2 *
            ((∫ ω, (cbp.genReal (k - 1) ω) ^ 2 ∂P) + hcrit.α ^ 2) := by
        rw [integral_add
              (f := fun ω ↦ cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω)
              (g := fun ω ↦ 2 * cbp.offspringMean⁻¹ ^ 2 *
                ((cbp.genReal (k - 1) ω) ^ 2 + hcrit.α ^ 2))
              ((integrable_const _).add (hint_z.const_mul _))
              ((hint_z2.add (integrable_const _)).const_mul _),
          integral_add (f := fun _ ↦ cbp.controlVar 0) (g := fun ω ↦ C₁ * cbp.genReal (k - 1) ω)
            (integrable_const _) (hint_z.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_add (f := fun ω ↦ (cbp.genReal (k - 1) ω) ^ 2) (g := fun _ ↦ hcrit.α ^ 2)
            hint_z2 (integrable_const _),
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
    _ ≤ cbp.controlVar 0 * (k : ℝ) ^ 2 + C₁ * ((ez0 + hcrit.α) * (k : ℝ) ^ 2) +
          2 * cbp.offspringMean⁻¹ ^ 2 * (C₂ * (k : ℝ) ^ 2 + hcrit.α ^ 2 * (k : ℝ) ^ 2) := by
        have hs1 : cbp.controlVar 0 ≤ cbp.controlVar 0 * (k : ℝ) ^ 2 :=
          le_mul_of_one_le_right (cbp.controlVar_nonneg 0) hk_sq
        have hs2 : C₁ * (∫ ω, cbp.genReal (k - 1) ω ∂P) ≤ C₁ * ((ez0 + hcrit.α) * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmean_le hC₁_pos.le
        have hs3 : 2 * cbp.offspringMean⁻¹ ^ 2 *
            ((∫ ω, (cbp.genReal (k - 1) ω) ^ 2 ∂P) + hcrit.α ^ 2) ≤
            2 * cbp.offspringMean⁻¹ ^ 2 * (C₂ * (k : ℝ) ^ 2 + hcrit.α ^ 2 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hsq_le (le_mul_of_one_le_right (sq_nonneg _) hk_sq)) (by positivity)
        exact add_le_add (add_le_add hs1 hs2) hs3
    _ ≤ C₃ * (k : ℝ) ^ 2 := by
        dsimp only [C₃]
        nlinarith

/-- **Equations (15)–(16)**: $L^1(P)$ convergence of the
diagonal Lindeberg term $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} A_{n+1,k}(Z_{k-1}) \to 0$
as $n \to \infty$ for every $T \ge 0$ and $\theta > 0$. -/
theorem tendsto_expectation_lindebergDiagTerm_sum (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω)) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := hcrit.exists_quadratic_bound_integral_controlSq
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  have hez0_nn : 0 ≤ ez0 := integral_nonneg fun _ ↦ cbp.genReal_nonneg 0 _
  let tailVar : ℕ → ℝ := fun n ↦
    ∫ ω, (cbp.centeredOffspring 0 0 ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω ∂P
  have htail_nn : ∀ n, 0 ≤ tailVar n := fun n ↦
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have htail_lim : Tendsto tailVar atTop (𝓝 0) :=
    tendsto_integral_sq_centeredOffspring_indicator_zero cbp hθ
  let B : ℕ → ℝ := fun n ↦
    (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * T ^ 2) * tailVar n +
      (C₃ * T ^ 3 * (4 * cbp.offspringVar ^ 2 / θ ^ 2)) * (1 / ((n : ℝ) + 1))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * T ^ 2) * tailVar n)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul htail_lim
    have h2 : Tendsto (fun n : ℕ ↦
        (C₃ * T ^ 3 * (4 * cbp.offspringVar ^ 2 / θ ^ 2)) * (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [B] using h1.add h2
  refine tendsto_scaled_sum_Icc_zero
    (fun n k ω ↦ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω)) B hB_lim
    (fun n k ω ↦ integral_nonneg fun _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (fun n k _ ↦ by
      let N : ℝ := (n : ℝ) + 1
      have hN : 0 < N := by dsimp only [N]; positivity
      have hint_ε := hcrit.integrable_controlMean_gen_pred k
      have hint_ν := hcrit.integrable_controlVar_gen_pred k
      have hint_ε2 := hcrit.integrable_controlMean_sq_gen_pred k
      refine Integrable.mono'
        ((hint_ε.mul_const (tailVar n)).add
          ((hint_ν.add hint_ε2).mul_const (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)))
        ((measurable_from_top : Measurable (cbp.lindebergDiagTerm n k θ)).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) :=
        integral_nonneg fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact cbp.lindebergDiagTerm_le n k hθ (cbp.gen (k - 1) ω))
    (fun n ↦ ?_)
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * T⌋₊
  have hK_le : (K : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
  have h_term_pt : ∀ k : ℕ, ∀ ω,
      cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ≤
        cbp.controlMean (cbp.gen (k - 1) ω) * tailVar n +
          (cbp.controlVar (cbp.gen (k - 1) ω) + (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
            (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) := fun k ω ↦
    cbp.lindebergDiagTerm_le n k hθ (cbp.gen (k - 1) ω)
  have h_term_int : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ∂P ≤
        cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) * tailVar n +
          C₃ * (K : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    have hint_z := (hcrit.memLp_genReal (k - 1)).integrable one_le_two
    have hint_ε := hcrit.integrable_controlMean_gen_pred k
    have hint_ν := hcrit.integrable_controlVar_gen_pred k
    have hint_ε2 := hcrit.integrable_controlMean_sq_gen_pred k
    have h_int_k : Integrable (fun ω ↦ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω)) P := by
      refine Integrable.mono'
        ((hint_ε.mul_const (tailVar n)).add
          ((hint_ν.add hint_ε2).mul_const (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)))
        ((measurable_from_top : Measurable (cbp.lindebergDiagTerm n k θ)).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) :=
        integral_nonneg fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact h_term_pt k ω
    have hε_int : ∫ ω, cbp.controlMean (cbp.gen (k - 1) ω) ∂P ≤
        cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) := by
      have heq : (fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω)) =
          fun ω ↦ cbp.offspringMean⁻¹ * (cbp.genReal (k - 1) ω + hcrit.α) := by
        ext ω; rw [hcrit.controlMean_eq, genReal_def]; ring
      rw [heq, integral_const_mul, integral_add hint_z (integrable_const _),
        integral_const, probReal_univ, one_smul, hcrit.integral_genReal_eq (k - 1)]
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hkK_r : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
      have h_lin : ez0 + ((k - 1 : ℕ) : ℝ) * hcrit.α + hcrit.α ≤ (ez0 + hcrit.α) * (K : ℝ) := by
        have h1 : ((k - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast (show k - 1 + 1 ≤ K by omega)
        have h2 : (((k - 1 : ℕ) : ℝ) + 1) * hcrit.α ≤ (K : ℝ) * hcrit.α :=
          mul_le_mul_of_nonneg_right h1 hcrit.α_pos.le
        have h3 : ez0 ≤ ez0 * (K : ℝ) := le_mul_of_one_le_right hez0_nn (hk_r.trans hkK_r)
        linarith
      calc cbp.offspringMean⁻¹ *
            (ez0 + ((k - 1 : ℕ) : ℝ) * hcrit.α + hcrit.α)
          ≤ cbp.offspringMean⁻¹ * ((ez0 + hcrit.α) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left h_lin (inv_nonneg.mpr cbp.offspringMean_nonneg)
        _ = cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) := by ring
    have hq_int : ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P ≤ C₃ * (K : ℝ) ^ 2 :=
      (hC₃ k hk1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkK) 2) hC₃_pos.le)
    calc ∫ ω, cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ∂P
        ≤ ∫ ω, (cbp.controlMean (cbp.gen (k - 1) ω) * tailVar n +
            (cbp.controlVar (cbp.gen (k - 1) ω) + (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
              (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)) ∂P :=
          integral_mono h_int_k
            ((hint_ε.mul_const (tailVar n)).add
              ((hint_ν.add hint_ε2).mul_const (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)))
            (h_term_pt k)
      _ = (∫ ω, cbp.controlMean (cbp.gen (k - 1) ω) ∂P) * tailVar n +
            (∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
              (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P) *
              (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) := by
          rw [integral_add
              (f := fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω) * tailVar n)
              (g := fun ω ↦ (cbp.controlVar (cbp.gen (k - 1) ω) +
                (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
                  (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2))
              (hint_ε.mul_const (tailVar n))
              ((hint_ν.add hint_ε2).mul_const (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)),
            integral_mul_const, integral_mul_const]
      _ ≤ cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) * tailVar n +
            C₃ * (K : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hε_int (htail_nn n))
            (mul_le_mul_of_nonneg_right hq_int (by positivity))
  have h_sum_le : ∑ k ∈ Finset.Icc 1 K, ∫ ω, cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ∂P ≤
      cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) ^ 2 * tailVar n +
        C₃ * (K : ℝ) ^ 3 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) := by
    calc ∑ k ∈ Finset.Icc 1 K, ∫ ω, cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ∂P
        ≤ ∑ _ ∈ Finset.Icc 1 K,
            (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) * tailVar n +
              C₃ * (K : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)) :=
          Finset.sum_le_sum h_term_int
      _ = (K : ℝ) * (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) * tailVar n +
            C₃ * (K : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (K : ℝ) ^ 2 * tailVar n +
            C₃ * (K : ℝ) ^ 3 * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2) := by ring
  have hK2 : (K : ℝ) ^ 2 ≤ N ^ 2 * T ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hK3 : (K : ℝ) ^ 3 ≤ N ^ 3 * T ^ 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have h_coeff_nn : 0 ≤ cbp.offspringMean⁻¹ * (ez0 + hcrit.α) :=
    mul_nonneg (inv_nonneg.mpr cbp.offspringMean_nonneg) (add_nonneg hez0_nn hcrit.α_pos.le)
  dsimp only [B]
  calc (1 / N ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) ∂P
      ≤ (1 / N ^ 2) *
          (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * (N ^ 2 * T ^ 2) * tailVar n +
            C₃ * (N ^ 3 * T ^ 3) * (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (h_sum_le.trans (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 h_coeff_nn) (htail_nn n))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK3 hC₃_pos.le) (by positivity))))
          (by positivity)
    _ = (cbp.offspringMean⁻¹ * (ez0 + hcrit.α) * T ^ 2) * tailVar n +
          (C₃ * T ^ 3 * (4 * cbp.offspringVar ^ 2 / θ ^ 2)) * (1 / N) := by
        field_simp [hN.ne', hθ.ne']

/-- **$L^1(P)$ convergence of the off-diagonal Lindeberg term** (Section 3, substep `c.1)`,
$B_{n,k}$ bound, line 464):
$E\left[\frac{1}{(n+1)^2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} |B_{n+1,k}(Z_{k-1})|\right] \to 0$
as $n \to \infty$ for every $T \ge 0$ and $\theta > 0$. -/
theorem tendsto_expectation_lindebergOffDiagTerm_sum (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)|) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := hcrit.exists_quadratic_bound_integral_controlSq
  let c₀ : ℝ := Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / θ
  have hc₀_nn : 0 ≤ c₀ :=
    div_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) cbp.offspringVar_nonneg) (Real.sqrt_nonneg _))
      hθ.le
  let A₃ : ℝ := c₀ * C₃ ^ (3 / 4 : ℝ)
  have hA₃_nn : 0 ≤ A₃ := mul_nonneg hc₀_nn (Real.rpow_nonneg hC₃_pos.le _)
  let B : ℕ → ℝ := fun n ↦
    (A₃ * T ^ (5 / 2 : ℝ)) * (1 / Real.sqrt ((n : ℝ) + 1))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) =
          fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1)) := by
        ext n; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [heq, ← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [B] using tendsto_const_nhds.mul hsqrt
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (fun n ↦ ?_) hB_lim
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * T⌋₊
  have hK_le : (K : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
  have h_pt : ∀ k : ℕ, ∀ ω,
      |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ≤
        (c₀ / N) * (cbp.controlVar (cbp.gen (k - 1) ω) +
          (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ) := by
    intro k ω
    have hb := cbp.abs_lindebergOffDiagTerm_le n k hθ (cbp.gen (k - 1) ω)
    refine hb.trans_eq ?_
    dsimp only [c₀, N]
    field_simp [hN.ne', hθ.ne']
  have h_rpow_int : ∀ k : ℕ,
      Integrable (fun ω ↦ (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ)) P ∧
      ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ) ∂P ≤
        (∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
          (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P) ^ (3 / 4 : ℝ) := fun k ↦
    integral_rpow_le_rpow_integral
      (((measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen (k - 1))).add
        (((measurable_from_top : Measurable cbp.controlMean).comp
          (cbp.measurable_gen (k - 1))).pow_const 2))
      (fun ω ↦ add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _))
      ((hcrit.integrable_controlVar_gen_pred k).add (hcrit.integrable_controlMean_sq_gen_pred k))
      (by norm_num) (by norm_num)
  have h_int_k : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)|) P := by
    intro k _
    refine Integrable.mono' ((h_rpow_int k).1.const_mul (c₀ / N))
      ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).comp
        ((measurable_from_top : Measurable (cbp.lindebergOffDiagTerm n k θ)).comp
          (cbp.measurable_gen (k - 1)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact h_pt k ω
  rw [integral_const_mul, integral_finsetSum _ h_int_k]
  have h_term_int : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ∂P ≤
        (A₃ / N) * (K : ℝ) ^ (3 / 2 : ℝ) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    have hq := (hC₃ k hk1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkK) 2) hC₃_pos.le)
    have hrp : (∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P) ^ (3 / 4 : ℝ) ≤
        C₃ ^ (3 / 4 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) := by
      calc (∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P) ^ (3 / 4 : ℝ)
          ≤ (C₃ * (K : ℝ) ^ 2) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦
              add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _)) hq (by norm_num)
        _ = C₃ ^ (3 / 4 : ℝ) * ((K : ℝ) ^ 2) ^ (3 / 4 : ℝ) :=
            Real.mul_rpow hC₃_pos.le (sq_nonneg _)
        _ = C₃ ^ (3 / 4 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
            congr 1; norm_num
    calc ∫ ω, |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ∂P
        ≤ ∫ ω, ((c₀ / N) * (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ)) ∂P :=
          integral_mono (h_int_k k hk) ((h_rpow_int k).1.const_mul _) (h_pt k)
      _ = (c₀ / N) * ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ) ∂P :=
          integral_const_mul _ _
      _ ≤ (c₀ / N) * (C₃ ^ (3 / 4 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left ((h_rpow_int k).2.trans hrp) (by positivity)
      _ = (A₃ / N) * (K : ℝ) ^ (3 / 2 : ℝ) := by dsimp only [A₃]; ring
  have h_sum_le : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ∂P ≤
      (A₃ / N) * (K : ℝ) ^ (5 / 2 : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ∂P
        ≤ ∑ _ ∈ Finset.Icc 1 K, ((A₃ / N) * (K : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum h_term_int
      _ = (A₃ / N) * ((K : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ = (A₃ / N) * (K : ℝ) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' (Nat.cast_nonneg K) (by norm_num)]
          congr 2; norm_num
  have hK52 : (K : ℝ) ^ (5 / 2 : ℝ) ≤ N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ) := by
    calc (K : ℝ) ^ (5 / 2 : ℝ)
        ≤ (N * T) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (by norm_num)
      _ = N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ) := Real.mul_rpow hN.le hT
  dsimp only [B]
  calc (1 / N ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)| ∂P
      ≤ (1 / N ^ 2) * ((A₃ / N) * (N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (h_sum_le.trans (mul_le_mul_of_nonneg_left hK52 (by positivity))) (by positivity)
    _ = A₃ * T ^ (5 / 2 : ℝ) * (N ^ (5 / 2 : ℝ) / (N ^ 2 * N)) := by
        field_simp [hN.ne']
    _ = A₃ * T ^ (5 / 2 : ℝ) * (1 / Real.sqrt N) := by
        rw [rpow_five_halves_div_cube_eq_one_div_sqrt hN]

/-- **$L^1(P)$ convergence of the control-tail Lindeberg term** (Section 3, substep `c.2)`,
$G_{n,k}$ bound, line 476):
$E\left[\frac{1}{(n+1)^2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} G_{n+1,k}(Z_{k-1})\right] \to 0$
as $n \to \infty$ for every $T \ge 0$ and $\theta > 0$. -/
theorem tendsto_expectation_lindebergControlTailTerm_sum (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω)) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := hcrit.exists_quadratic_bound_integral_controlSq
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hcrit.exists_controlVar_le_linear
  let ez0 : ℝ := ∫ ω, cbp.genReal 0 ω ∂P
  have hez0_nn : 0 ≤ ez0 := integral_nonneg fun _ ↦ cbp.genReal_nonneg 0 _
  let C₄ : ℝ := cbp.controlVar 0 + C₁ * (ez0 + hcrit.α) + 1
  have hC₄_pos : 0 < C₄ := by
    have hv0 := cbp.controlVar_nonneg 0
    have hα := hcrit.α_pos
    dsimp only [C₄]
    nlinarith
  let c₁ : ℝ := cbp.offspringVar / θ
  have hc₁_nn : 0 ≤ c₁ := div_nonneg cbp.offspringVar_nonneg hθ.le
  let A₄ : ℝ := c₁ * Real.sqrt C₃ * Real.sqrt C₄
  have hA₄_nn : 0 ≤ A₄ :=
    mul_nonneg (mul_nonneg hc₁_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let B : ℕ → ℝ := fun n ↦
    (A₄ * T ^ (5 / 2 : ℝ)) * (1 / Real.sqrt ((n : ℝ) + 1))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) =
          fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1)) := by
        ext n; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [heq, ← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [B] using tendsto_const_nhds.mul hsqrt
  refine tendsto_scaled_sum_Icc_zero
    (fun n k ω ↦ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω)) B hB_lim
    (fun n k ω ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (fun n k _ ↦ by
      let N : ℝ := (n : ℝ) + 1
      have hN : 0 < N := by dsimp only [N]; positivity
      refine Integrable.mono' ((hcrit.integrable_sqrt_control_prod k).const_mul (c₁ / N))
        ((measurable_from_top : Measurable (cbp.lindebergControlTailTerm n k θ)).comp
          (cbp.measurable_gen (k - 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) :=
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hb := cbp.lindebergControlTailTerm_le n k hθ (cbp.gen (k - 1) ω)
      refine hb.trans_eq ?_
      dsimp only [c₁, N]; field_simp [hN.ne', hθ.ne'])
    (fun n ↦ ?_)
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * T⌋₊
  have hK_le : (K : ℝ) ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
  have h_pt : ∀ k : ℕ, ∀ ω,
      cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ≤
        (c₁ / N) * (Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
          (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
          Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω))) := by
    intro k ω
    have hb := cbp.lindebergControlTailTerm_le n k hθ (cbp.gen (k - 1) ω)
    refine hb.trans_eq ?_
    dsimp only [c₁, N]
    field_simp [hN.ne', hθ.ne']
  have h_int_k : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω)) P := by
    intro k _
    refine Integrable.mono' ((hcrit.integrable_sqrt_control_prod k).const_mul (c₁ / N))
      ((measurable_from_top : Measurable (cbp.lindebergControlTailTerm n k θ)).comp
        (cbp.measurable_gen (k - 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact h_pt k ω
  have h_term_int : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ∂P ≤
        (A₄ / N) * (K : ℝ) ^ (3 / 2 : ℝ) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    have hkK_r : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
    have hint_z := (hcrit.memLp_genReal (k - 1)).integrable one_le_two
    have hint_ν := hcrit.integrable_controlVar_gen_pred k
    have hint_ε2 := hcrit.integrable_controlMean_sq_gen_pred k
    have hν_int_le : ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P ≤ C₄ * (K : ℝ) := by
      have hpt_ν : ∀ ω, cbp.controlVar (cbp.gen (k - 1) ω) ≤
          cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω := by
        intro ω
        rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
        · simp [h0, genReal_def]
        · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
          rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]
      calc ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P
          ≤ ∫ ω, (cbp.controlVar 0 + C₁ * cbp.genReal (k - 1) ω) ∂P :=
            integral_mono hint_ν ((integrable_const _).add (hint_z.const_mul _)) hpt_ν
        _ = cbp.controlVar 0 + C₁ * ∫ ω, cbp.genReal (k - 1) ω ∂P := by
            rw [integral_add (integrable_const _) (hint_z.const_mul _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
        _ ≤ C₄ * (K : ℝ) := by
            rw [hcrit.integral_genReal_eq (k - 1)]
            have hk_sub_le : ((k - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast (show k - 1 ≤ K by omega)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
            have hK_step : (C₁ * hcrit.α) * ((k - 1 : ℕ) : ℝ) ≤ (C₁ * hcrit.α) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hk_sub_le (mul_nonneg hC₁_pos.le hcrit.α_pos.le)
            have hK_base : (cbp.controlVar 0 + C₁ * ∫ ω, cbp.genReal 0 ω ∂P) * 1 ≤
                (cbp.controlVar 0 + C₁ * ∫ ω, cbp.genReal 0 ω ∂P) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hK1
                (add_nonneg (cbp.controlVar_nonneg 0) (mul_nonneg hC₁_pos.le hez0_nn))
            have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
            change cbp.controlVar 0 + C₁ * (∫ ω, cbp.genReal 0 ω ∂P + ↑(k - 1) * hcrit.α) ≤
              (cbp.controlVar 0 + C₁ * (∫ ω, cbp.genReal 0 ω ∂P + hcrit.α) + 1) * (K : ℝ)
            linarith
    have hq_le : ∫ ω, (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ∂P ≤ C₃ * (K : ℝ) ^ 2 :=
      (hC₃ k hk1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hkK_r 2) hC₃_pos.le)
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt
      (by positivity : 0 ≤ C₃ * (K : ℝ) ^ 2) (by positivity : 0 ≤ C₄ * (K : ℝ))
      (((measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen (k - 1))).add
        (((measurable_from_top : Measurable cbp.controlMean).comp
          (cbp.measurable_gen (k - 1))).pow_const 2)).sqrt
      ((measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen (k - 1))).sqrt
      ((hint_ν.add hint_ε2).congr (Eventually.of_forall fun ω ↦
        (Real.sq_sqrt (add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _))).symm))
      (hint_ν.congr (Eventually.of_forall fun ω ↦
        (Real.sq_sqrt (cbp.controlVar_nonneg _)).symm))
      (by
        simp only [Function.comp_apply, Pi.add_apply]
        have heq : (fun ω ↦ Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ 2) =
            fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω) +
              (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 :=
          funext fun _ ↦ Real.sq_sqrt (add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _))
        rw [heq]; exact hq_le)
      (by
        simp only [Function.comp_apply]
        have heq : (fun ω ↦ Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)) ^ 2) =
            fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω) :=
          funext fun _ ↦ Real.sq_sqrt (cbp.controlVar_nonneg _)
        rw [heq]; exact hν_int_le)
    simp only [Function.comp_apply, Pi.add_apply] at hcs
    have h_abs_eq : ∫ ω, |Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
        (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
        Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω))| ∂P =
        ∫ ω, Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
          (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
          Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [h_abs_eq] at hcs
    have hsqrt_prod :
        Real.sqrt (C₃ * (K : ℝ) ^ 2) * Real.sqrt (C₄ * (K : ℝ)) =
          Real.sqrt C₃ * Real.sqrt C₄ * (K : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul hC₃_pos.le, Real.sqrt_sq (Nat.cast_nonneg K), Real.sqrt_mul hC₄_pos.le]
      have hK32 : (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg K) (by norm_num)]
        congr 1; norm_num
      calc Real.sqrt C₃ * (K : ℝ) * (Real.sqrt C₄ * Real.sqrt (K : ℝ))
          = Real.sqrt C₃ * Real.sqrt C₄ * ((K : ℝ) * Real.sqrt (K : ℝ)) := by ring
        _ = Real.sqrt C₃ * Real.sqrt C₄ * (K : ℝ) ^ (3 / 2 : ℝ) := by rw [hK32]
    calc ∫ ω, cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ∂P
        ≤ ∫ ω, ((c₁ / N) * (Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
            Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)))) ∂P :=
          integral_mono (h_int_k k hk) ((hcrit.integrable_sqrt_control_prod k).const_mul _)
            (h_pt k)
      _ = (c₁ / N) * ∫ ω, Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω) +
            (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) *
            Real.sqrt (cbp.controlVar (cbp.gen (k - 1) ω)) ∂P :=
          integral_const_mul _ _
      _ ≤ (c₁ / N) * (Real.sqrt C₃ * Real.sqrt C₄ * (K : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcs.trans_eq hsqrt_prod) (by positivity)
      _ = (A₄ / N) * (K : ℝ) ^ (3 / 2 : ℝ) := by dsimp only [A₄]; ring
  have h_sum_le : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ∂P ≤
      (A₄ / N) * (K : ℝ) ^ (5 / 2 : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ∂P
        ≤ ∑ _ ∈ Finset.Icc 1 K, ((A₄ / N) * (K : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum h_term_int
      _ = (A₄ / N) * ((K : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ = (A₄ / N) * (K : ℝ) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' (Nat.cast_nonneg K) (by norm_num)]
          congr 2; norm_num
  have hK52 : (K : ℝ) ^ (5 / 2 : ℝ) ≤ N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ) := by
    calc (K : ℝ) ^ (5 / 2 : ℝ)
        ≤ (N * T) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (by norm_num)
      _ = N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ) := Real.mul_rpow hN.le hT
  dsimp only [B]
  calc (1 / N ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) ∂P
      ≤ (1 / N ^ 2) * ((A₄ / N) * (N ^ (5 / 2 : ℝ) * T ^ (5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (h_sum_le.trans (mul_le_mul_of_nonneg_left hK52 (by positivity))) (by positivity)
    _ = A₄ * T ^ (5 / 2 : ℝ) * (N ^ (5 / 2 : ℝ) / (N ^ 2 * N)) := by
        field_simp [hN.ne']
    _ = A₄ * T ^ (5 / 2 : ℝ) * (1 / Real.sqrt N) := by
        rw [rpow_five_halves_div_cube_eq_one_div_sqrt hN]

private lemma integrable_and_condExp_future_eval (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (r : ℕ) (Φ : ℕ → Ω → ℝ)
    (hΦ_fut : ∀ z, Measurable[cbp.futureSigma r] (Φ z))
    (hΦ_nn : ∀ z ω, 0 ≤ Φ z ω)
    (hΦ_int : ∀ z, Integrable (Φ z) P)
    (hg_int : Integrable (fun ω ↦ ∫ ω', Φ (cbp.gen r ω) ω' ∂P) P) :
    Integrable (fun ω ↦ Φ (cbp.gen r ω) ω) P ∧
      P[(fun ω ↦ Φ (cbp.gen r ω) ω) | cbp.natFiltration r] =ᵐ[P]
        fun ω ↦ ∫ ω', Φ (cbp.gen r ω) ω' ∂P := by
  let g : ℕ → ℝ := fun z ↦ ∫ ω', Φ z ω' ∂P
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ integral_nonneg (hΦ_nn z)
  have h_piece : ∀ (S : Set Ω) (z : ℕ), MeasurableSet[cbp.natFiltration r] S →
      (∀ ω ∈ S, cbp.gen r ω = z) →
      ∫ ω in S, Φ (cbp.gen r ω) ω ∂P = P.real S * g z := by
    intro S z hS_fil hS_eq
    have hS_amb : MeasurableSet S := (cbp.natFiltration.le r) _ hS_fil
    have hcongr : Set.EqOn (fun ω ↦ Φ (cbp.gen r ω) ω) (Φ z) S := fun ω hω ↦ by
      simp [hS_eq ω hω]
    rw [setIntegral_congr_fun hS_amb hcongr]
    have h_raw : Indep (MeasurableSpace.comap (Φ z) inferInstance) (cbp.natFiltration r) P :=
      indep_of_indep_of_le_left (cbp.indep_futureSigma_natFiltration r) (hΦ_fut z).comap_le
    have hind : IndepFun (Set.indicator S (fun _ ↦ (1 : ℝ))) (Φ z) P :=
      (indep_of_indep_of_le_right h_raw ((measurable_const.indicator hS_fil).comap_le)).symm
    have hmul : ∫ ω, ((Set.indicator S (fun _ ↦ (1 : ℝ))) * Φ z) ω ∂P =
        ∫ ω in S, Φ z ω ∂P := by
      rw [← integral_indicator hS_amb]
      congr 1 with ω; simp only [Pi.mul_apply]; by_cases hω : ω ∈ S <;> simp [hω]
    rw [← hmul, hind.integral_mul_eq_mul_integral
      (measurable_const.indicator hS_amb).aestronglyMeasurable (hΦ_int z).aestronglyMeasurable,
      integral_indicator hS_amb, setIntegral_const, smul_eq_mul, mul_one]
  let U : ℕ → Set Ω := fun z ↦ {ω | cbp.gen r ω = z}
  have hU_fil : ∀ z, MeasurableSet[cbp.natFiltration r] (U z) := fun z ↦
    (cbp.measurable_gen_natFiltration r) (measurableSet_singleton z)
  have hU_amb : ∀ z, MeasurableSet (U z) := fun z ↦ (cbp.natFiltration.le r) _ (hU_fil z)
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun z₁ z₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hU_union : (⋃ z, U z) = Set.univ := by ext ω; simp [U]
  have h_sum_g : Summable (fun z : ℕ ↦ P.real (U z) * g z) := by
    have hs := (hasSum_integral_iUnion hU_amb hU_disj
      (by rw [hU_union]; exact hg_int.integrableOn)).summable
    refine hs.congr fun z ↦ ?_
    rw [setIntegral_congr_fun (hU_amb z) (g := fun _ ↦ g z)
        (fun ω (hω : cbp.gen r ω = z) ↦ by simp [g, hω]),
      setIntegral_const, smul_eq_mul]
  have hint_Φ : Integrable (fun ω ↦ Φ (cbp.gen r ω) ω) P := by
    rw [← integrableOn_univ, ← hU_union]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun z ↦ (hΦ_int z).integrableOn.congr_fun
        (fun ω (hω : cbp.gen r ω = z) ↦ by simp [hω]) (hU_amb z)) ?_
    have hnorm : ∀ z, ∫ ω in U z, ‖Φ (cbp.gen r ω) ω‖ ∂P = P.real (U z) * g z := fun z ↦ by
      rw [setIntegral_congr_fun (hU_amb z) (g := fun ω ↦ Φ (cbp.gen r ω) ω)
        (fun ω _ ↦ Real.norm_of_nonneg (hΦ_nn _ _))]
      exact h_piece (U z) z (hU_fil z) fun _ hω ↦ hω
    simp_rw [hnorm]
    exact h_sum_g
  refine ⟨hint_Φ, (ae_eq_condExp_of_forall_setIntegral_eq (cbp.natFiltration.le r) hint_Φ
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_)
    (((measurable_from_top : Measurable g).comp
      (cbp.measurable_gen_natFiltration r)).stronglyMeasurable.aestronglyMeasurable)).symm⟩
  let B : ℕ → Set Ω := fun z ↦ A ∩ U z
  have hB_fil : ∀ z, MeasurableSet[cbp.natFiltration r] (B z) := fun z ↦ hA.inter (hU_fil z)
  have hB_amb : ∀ z, MeasurableSet (B z) := fun z ↦ (cbp.natFiltration.le r) _ (hB_fil z)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun z₁ z₂ hne ↦
    (hU_disj hne).mono inter_subset_right inter_subset_right
  have hB_union : (⋃ z, B z) = A := by ext ω; simp [B, U]
  rw [← hB_union, integral_iUnion hB_amb hB_disj hg_int.integrableOn,
    integral_iUnion hB_amb hB_disj hint_Φ.integrableOn]
  congr 1
  ext z
  rw [h_piece (B z) z (hB_fil z) fun _ hω ↦ hω.2,
    setIntegral_congr_fun (hB_amb z) (g := fun _ ↦ g z)
      (fun ω (hω : ω ∈ B z) ↦ by simp [g, show cbp.gen r ω = z from hω.2]),
    setIntegral_const, smul_eq_mul]

private lemma measurable_fixedControlCenteredOffspringSum_futureSigma
    (cbp : ControlledBranchingProcess Ω P) (r z : ℕ) :
    Measurable[cbp.futureSigma r] (cbp.fixedControlCenteredOffspringSum (r + 1) z) := by
  have h_off : ∀ j, Measurable[cbp.futureSigma r] (cbp.centeredOffspring r j) := fun j ↦
    (measurable_from_top.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
        (S := futureIdx r) (i := Sum.inl (r, j)) rfl)).sub measurable_const
  have hsum : @Measurable (ℕ × Ω) ℝ
      (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma r)) inferInstance
      (fun p ↦ cbp.centeredOffspringSumAt (r + 1) p.1 p.2) :=
    measurable_from_prod_countable_right (mβ := cbp.futureSigma r) fun l ↦
      Finset.measurable_sum (Finset.range l)
        (f := fun j ω ↦ cbp.centeredOffspring r j ω) fun j _ ↦ h_off j
  have hctrl : Measurable[cbp.futureSigma r] (cbp.control r z) :=
    cbp.measurable_control_blockSigma (S := futureIdx r) rfl z
  have h_id_fut : @Measurable Ω Ω (cbp.futureSigma r) (cbp.futureSigma r) id := measurable_id
  have hpair : @Measurable Ω (ℕ × Ω) (cbp.futureSigma r)
      (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma r))
      (fun ω ↦ (cbp.control r z ω, ω)) :=
    Measurable.prodMk (m := cbp.futureSigma r) hctrl h_id_fut
  exact hsum.comp hpair

private lemma integrable_lindebergDiagTerm_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω)) P := by
  let N : ℝ := (n : ℝ) + 1
  let tailVar : ℝ := ∫ ω, (cbp.centeredOffspring 0 0 ω) ^ 2 *
    Set.indicator {ω' | N * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω ∂P
  refine Integrable.mono'
    (((hcrit.integrable_controlMean_gen_pred k).mul_const tailVar).add
      (((hcrit.integrable_controlVar_gen_pred k).add
        (hcrit.integrable_controlMean_sq_gen_pred k)).mul_const
          (4 * cbp.offspringVar ^ 2 / (N * θ) ^ 2)))
    ((measurable_from_top : Measurable (cbp.lindebergDiagTerm n k θ)).comp
      (cbp.measurable_gen (k - 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ cbp.lindebergDiagTerm n k θ (cbp.gen (k - 1) ω) :=
    integral_nonneg fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact cbp.lindebergDiagTerm_le n k hθ (cbp.gen (k - 1) ω)

private lemma integrable_abs_lindebergOffDiagTerm_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ |cbp.lindebergOffDiagTerm n k θ (cbp.gen (k - 1) ω)|) P := by
  have h_rpow : Integrable (fun ω ↦ (cbp.controlVar (cbp.gen (k - 1) ω) +
      (cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) ^ (3 / 4 : ℝ)) P :=
    (integral_rpow_le_rpow_integral
      (((measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen (k - 1))).add
        (((measurable_from_top : Measurable cbp.controlMean).comp
          (cbp.measurable_gen (k - 1))).pow_const 2))
      (fun _ ↦ add_nonneg (cbp.controlVar_nonneg _) (sq_nonneg _))
      ((hcrit.integrable_controlVar_gen_pred k).add (hcrit.integrable_controlMean_sq_gen_pred k))
      (by norm_num) (by norm_num)).1
  refine Integrable.mono'
    (h_rpow.const_mul
      (Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / (((n : ℝ) + 1) * θ)))
    ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).comp
      ((measurable_from_top : Measurable (cbp.lindebergOffDiagTerm n k θ)).comp
        (cbp.measurable_gen (k - 1)))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact cbp.abs_lindebergOffDiagTerm_le n k hθ (cbp.gen (k - 1) ω)

private lemma integrable_lindebergControlTailTerm_gen_pred (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω)) P := by
  refine Integrable.mono'
    ((hcrit.integrable_sqrt_control_prod k).const_mul (cbp.offspringVar / (((n : ℝ) + 1) * θ)))
    ((measurable_from_top : Measurable (cbp.lindebergControlTailTerm n k θ)).comp
      (cbp.measurable_gen (k - 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hb := cbp.lindebergControlTailTerm_le n k hθ (cbp.gen (k - 1) ω)
  refine hb.trans_eq ?_
  ring

/-- **Conditional expectation identity for substep `c.1)`**: for every $k \ge 1$,
$n \in \mathbb{N}$, and $\theta > 0$,
$$E[N_k^2 \mathbb{I}_{\{|N_k| > (n+1)\theta\}} \mid \mathcal{F}_{k-1}] = F_{n+1, k}(Z_{k-1})$$
almost surely. -/
theorem condExp_randomCenteredOffspringSum_sq_indicator_eq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ (cbp.randomCenteredOffspringSum k ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.randomCenteredOffspringSum k ω'|} 1 ω) P ∧
    P[(fun ω ↦ (cbp.randomCenteredOffspringSum k ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.randomCenteredOffspringSum k ω'|} 1 ω) |
      cbp.natFiltration (k - 1)] =ᵐ[P]
      fun ω ↦ cbp.lindebergTruncatedSum n k θ (cbp.gen (k - 1) ω) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let Φ : ℕ → Ω → ℝ := fun z ω ↦
    (cbp.fixedControlCenteredOffspringSum (r + 1) z ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ <
        |cbp.fixedControlCenteredOffspringSum (r + 1) z ω'|} 1 ω
  have hΦ_eval : (fun ω ↦ Φ (cbp.gen r ω) ω) =
      fun ω ↦ (cbp.randomCenteredOffspringSum (r + 1) ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.randomCenteredOffspringSum (r +
          1) ω'|} 1 ω := by
    ext ω
    dsimp only [Φ]
    have hsum : cbp.fixedControlCenteredOffspringSum (r + 1) (cbp.gen r ω) ω =
        cbp.randomCenteredOffspringSum (r + 1) ω := rfl
    by_cases hgt : ((n : ℝ) + 1) * θ < |cbp.randomCenteredOffspringSum (r + 1) ω| <;>
      simp [hsum, hgt]
  have hΦ_fut : ∀ z, Measurable[cbp.futureSigma r] (Φ z) := fun z ↦ by
    have hm := measurable_fixedControlCenteredOffspringSum_futureSigma cbp r z
    have hset : MeasurableSet[cbp.futureSigma r]
        {ω' | ((n : ℝ) + 1) * θ < |cbp.fixedControlCenteredOffspringSum (r + 1) z ω'|} :=
      measurableSet_lt measurable_const
        ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).comp hm)
    exact (hm.pow_const 2).mul (measurable_const.indicator hset)
  have hΦ_int : ∀ z, Integrable (Φ z) P := fun z ↦
    integrable_mul_indicator_one (cbp.integrable_sq_fixedControlCenteredOffspringSum (r + 1) z)
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (cbp.measurable_fixedControlCenteredOffspringSum (r +
          1) z)))
  have hg_int : Integrable (fun ω ↦ cbp.lindebergTruncatedSum n (r + 1) θ (cbp.gen r ω)) P := by
    refine Integrable.mono'
      ((hcrit.integrable_lindebergDiagTerm_gen_pred n (r + 1) hθ).add
        (hcrit.integrable_abs_lindebergOffDiagTerm_gen_pred n (r + 1) hθ))
      ((measurable_from_top : Measurable (cbp.lindebergTruncatedSum n (r + 1) θ)).comp
        (cbp.measurable_gen r)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ cbp.lindebergTruncatedSum n (r + 1) θ (cbp.gen r ω) :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, cbp.lindebergTruncatedSum_eq_diag_add_offDiag]
    simp only [Pi.add_apply, Nat.add_sub_cancel]
    exact add_le_add le_rfl (le_abs_self _)
  have hres := integrable_and_condExp_future_eval cbp r Φ hΦ_fut
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    hΦ_int hg_int
  have hΦ_int_eq : (fun ω ↦ ∫ ω', Φ (cbp.gen r ω) ω' ∂P) =
      fun ω ↦ cbp.lindebergTruncatedSum n (r + 1) θ (cbp.gen r ω) := rfl
  rw [hΦ_eval, hΦ_int_eq] at hres
  exact hres

/-- **Conditional expectation identity for substep `c.2)`**: for every $k \ge 1$,
$n \in \mathbb{N}$, and $\theta > 0$,
$$E[N_k^2 \mathbb{I}_{\{|\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1})| > (n+1)\theta\}} \mid
\mathcal{F}_{k-1}] = G_{n+1, k}(Z_{k-1})$$
almost surely. -/
theorem condExp_randomCenteredOffspringSum_sq_controlTail_eq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ (cbp.randomCenteredOffspringSum k ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ <
        |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
          cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω) P ∧
    P[(fun ω ↦ (cbp.randomCenteredOffspringSum k ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ <
        |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
          cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω) |
      cbp.natFiltration (k - 1)] =ᵐ[P]
      fun ω ↦ cbp.lindebergControlTailTerm n k θ (cbp.gen (k - 1) ω) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let Φ : ℕ → Ω → ℝ := fun z ω ↦
    (cbp.fixedControlCenteredOffspringSum (r + 1) z ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ <
        |(cbp.control r z ω' : ℝ) - cbp.controlMean z|} 1 ω
  have hΦ_eval : (fun ω ↦ Φ (cbp.gen r ω) ω) =
      fun ω ↦ (cbp.randomCenteredOffspringSum (r + 1) ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ <
          |(cbp.control r (cbp.gen r ω') ω' : ℝ) - cbp.controlMean (cbp.gen r ω')|} 1 ω := by
    ext ω
    dsimp only [Φ]
    have hsum : cbp.fixedControlCenteredOffspringSum (r + 1) (cbp.gen r ω) ω =
        cbp.randomCenteredOffspringSum (r + 1) ω := rfl
    by_cases hgt : ((n : ℝ) + 1) * θ <
        |(cbp.control r (cbp.gen r ω) ω : ℝ) - cbp.controlMean (cbp.gen r ω)| <;>
      simp [hsum, hgt]
  have hΦ_fut : ∀ z, Measurable[cbp.futureSigma r] (Φ z) := fun z ↦ by
    have hm := measurable_fixedControlCenteredOffspringSum_futureSigma cbp r z
    have hctrl : Measurable[cbp.futureSigma r]
        (fun ω ↦ (cbp.control r z ω : ℝ) - cbp.controlMean z) :=
      (measurable_from_top.comp
        (cbp.measurable_control_blockSigma (S := futureIdx r) rfl z)).sub measurable_const
    have hset : MeasurableSet[cbp.futureSigma r]
        {ω' | ((n : ℝ) + 1) * θ < |(cbp.control r z ω' : ℝ) - cbp.controlMean z|} :=
      measurableSet_lt measurable_const
        ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).comp hctrl)
    exact (hm.pow_const 2).mul (measurable_const.indicator hset)
  have hΦ_int : ∀ z, Integrable (Φ z) P := fun z ↦
    integrable_mul_indicator_one (cbp.integrable_sq_fixedControlCenteredOffspringSum (r + 1) z)
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          ((measurable_from_top.comp (cbp.measurable_control r z)).sub measurable_const)))
  have hres := integrable_and_condExp_future_eval cbp r Φ hΦ_fut
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    hΦ_int (hcrit.integrable_lindebergControlTailTerm_gen_pred n (r + 1) hθ)
  have hΦ_int_eq : (fun ω ↦ ∫ ω', Φ (cbp.gen r ω) ω' ∂P) =
      fun ω ↦ cbp.lindebergControlTailTerm n (r + 1) θ (cbp.gen r ω) := rfl
  rw [hΦ_eval, hΦ_int_eq] at hres
  exact hres

/-- **$L^1(P)$ Lindeberg convergence (Section 3, Condition `c)`)**: for every $T \ge 0$ and
$\theta > 0$,
$$E\left[\frac{1}{(n+1)^2} \sum_{k=1}^{\lfloor (n+1)T \rfloor}
M_k^2 \mathbb{I}_{\{|M_k| > (n+1)\theta\}}\right] \to 0$$
as $n \to \infty$. -/
theorem tendsto_expectation_martingaleDiff_sq_indicator (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          (hcrit.martingaleDiff k ω) ^ 2 *
            Set.indicator {ω' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P)
      atTop (𝓝 0) := by
  have hθ1 : 0 < θ / 2 := half_pos hθ
  have hθ2 : 0 < θ / (2 * cbp.offspringMean) :=
    div_pos hθ (mul_pos two_pos hcrit.offspringMean_pos)
  let B : ℕ → ℝ := fun n ↦
    2 * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
            cbp.lindebergDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω)) ∂P) +
      2 * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
            |cbp.lindebergOffDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω)|) ∂P) +
      2 * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
            cbp.lindebergControlTailTerm n k (θ / (2 * cbp.offspringMean))
              (cbp.gen (k - 1) ω)) ∂P) +
      2 * cbp.offspringMean ^ 2 * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
            cbp.controlVar (cbp.gen (k - 1) ω)) ∂P)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 := (hcrit.tendsto_expectation_lindebergDiagTerm_sum hT hθ1).const_mul 2
    have h2 := (hcrit.tendsto_expectation_lindebergOffDiagTerm_sum hT hθ1).const_mul 2
    have h3 := (hcrit.tendsto_expectation_lindebergControlTailTerm_sum hT hθ2).const_mul 2
    have h4 := (hcrit.tendsto_expectation_sum_controlVar_div_sq hT).const_mul
      (2 * cbp.offspringMean ^ 2)
    simpa [B] using ((h1.add h2).add h3).add h4
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
    (fun n ↦ ?_) hB_lim
  let N : ℝ := (n : ℝ) + 1
  let K : ℕ := ⌊N * T⌋₊
  have hint_M : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦
      (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * θ < |hcrit.martingaleDiff k ω'|} 1 ω) P := fun k _ ↦
    integrable_mul_indicator_one (hcrit.memLp_martingaleDiff k).integrable_sq
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hcrit.measurable_martingaleDiff k)))
  have h_term_le : ∀ k ∈ Finset.Icc 1 K,
      (∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * θ < |hcrit.martingaleDiff k ω'|} 1 ω ∂P) ≤
      2 * (∫ ω, cbp.lindebergDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω) ∂P) +
        2 * (∫ ω, |cbp.lindebergOffDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω)| ∂P) +
        2 * (∫ ω, cbp.lindebergControlTailTerm n k (θ / (2 * cbp.offspringMean))
              (cbp.gen (k - 1) ω) ∂P) +
        2 * cbp.offspringMean ^ 2 * (∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨hint1, hce1⟩ := hcrit.condExp_randomCenteredOffspringSum_sq_indicator_eq hk1 n hθ1
    obtain ⟨hint2, hce2⟩ := hcrit.condExp_randomCenteredOffspringSum_sq_controlTail_eq hk1 n hθ2
    have hint3 := hcrit.integrable_sq_control_sub_controlMean hk1
    have hce3 := hcrit.condExp_control_sub_controlMean_sq_eq hk1
    have heq_t1 : N * (θ / 2) = N * θ / 2 := by ring
    have heq_t2 : N * (θ / (2 * cbp.offspringMean)) = N * θ / (2 * cbp.offspringMean) := by ring
    have hpt : ∀ ω, (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * θ < |hcrit.martingaleDiff k ω'|} 1 ω ≤
        2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / 2) < |cbp.randomCenteredOffspringSum k ω'|} 1 ω) +
        2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / (2 * cbp.offspringMean)) <
            |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
              cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω) +
        2 * cbp.offspringMean ^ 2 *
          ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 := fun ω ↦ by
      rw [heq_t1, heq_t2]
      exact hcrit.martingaleDiff_sq_indicator_le hk1 n hθ ω
    have hint12 : Integrable (fun ω ↦
        2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / 2) < |cbp.randomCenteredOffspringSum k ω'|} 1 ω) +
        2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / (2 * cbp.offspringMean)) <
            |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
              cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω)) P :=
      (hint1.const_mul 2).add (hint2.const_mul 2)
    have hmono := integral_mono (hint_M k hk)
      (hint12.add (hint3.const_mul (2 * cbp.offspringMean ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint12 (hint3.const_mul (2 * cbp.offspringMean ^ 2)),
      integral_add (hint1.const_mul 2) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hi1 : ∫ ω, (cbp.randomCenteredOffspringSum k ω) ^ 2 *
        Set.indicator {ω' | N * (θ / 2) < |cbp.randomCenteredOffspringSum k ω'|} 1 ω ∂P ≤
        (∫ ω, cbp.lindebergDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω) ∂P) +
        (∫ ω, |cbp.lindebergOffDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω)| ∂P) := by
      rw [← integral_condExp (cbp.natFiltration.le (k - 1)), integral_congr_ae hce1]
      have hA_int := hcrit.integrable_lindebergDiagTerm_gen_pred n k hθ1
      have hB_int := hcrit.integrable_abs_lindebergOffDiagTerm_gen_pred n k hθ1
      have hF_int : Integrable (fun ω ↦ cbp.lindebergTruncatedSum n k (θ / 2)
          (cbp.gen (k - 1) ω)) P := by
        refine Integrable.mono' (hA_int.add hB_int)
          ((measurable_from_top : Measurable (cbp.lindebergTruncatedSum n k (θ / 2))).comp
            (cbp.measurable_gen (k - 1))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ cbp.lindebergTruncatedSum n k (θ / 2) (cbp.gen (k - 1) ω) :=
          integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, cbp.lindebergTruncatedSum_eq_diag_add_offDiag]
        simp only [Pi.add_apply]
        exact add_le_add le_rfl (le_abs_self _)
      calc ∫ ω, cbp.lindebergTruncatedSum n k (θ / 2) (cbp.gen (k - 1) ω) ∂P
          ≤ ∫ ω, (cbp.lindebergDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω) +
              |cbp.lindebergOffDiagTerm n k (θ / 2) (cbp.gen (k - 1) ω)|) ∂P :=
            integral_mono hF_int (hA_int.add hB_int) fun ω ↦ by
              rw [cbp.lindebergTruncatedSum_eq_diag_add_offDiag]
              exact add_le_add le_rfl (le_abs_self _)
        _ = _ := integral_add hA_int hB_int
    have hi2 : ∫ ω, (cbp.randomCenteredOffspringSum k ω) ^ 2 *
        Set.indicator {ω' | N * (θ / (2 * cbp.offspringMean)) <
          |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω ∂P =
        ∫ ω, cbp.lindebergControlTailTerm n k (θ / (2 * cbp.offspringMean))
          (cbp.gen (k - 1) ω) ∂P := by
      rw [← integral_condExp (cbp.natFiltration.le (k - 1)), integral_congr_ae hce2]
    have hi3 : ∫ ω, ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
        cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 ∂P =
        ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P := by
      rw [← integral_condExp (cbp.natFiltration.le (k - 1)), integral_congr_ae hce3]
    rw [hi2, hi3] at hmono
    linarith
  change ∫ ω, (1 / N ^ 2) * (∑ k ∈ Finset.Icc 1 K,
      (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * θ < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P ≤ B n
  rw [integral_const_mul, integral_finsetSum _ hint_M]
  dsimp only [B]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
        hcrit.integrable_lindebergDiagTerm_gen_pred n k hθ1,
      integral_const_mul, integral_finsetSum _ fun k _ ↦
        hcrit.integrable_abs_lindebergOffDiagTerm_gen_pred n k hθ1,
      integral_const_mul, integral_finsetSum _ fun k _ ↦
        hcrit.integrable_lindebergControlTailTerm_gen_pred n k hθ2,
      integral_const_mul, integral_finsetSum _ fun k _ ↦
        hcrit.integrable_controlVar_gen_pred k]
  have hsum := Finset.sum_le_sum h_term_le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / N ^ 2 by positivity)
  refine hmul.trans_eq ?_
  dsimp only [N, K]
  ring

/-- **Ispány–Pap Condition (iii) (`c)` in Section 3)**: for every $T \ge 0$ and $\theta > 0$,
$$\frac{1}{(n+1)^2} \sum_{k=1}^{\lfloor (n+1)T \rfloor}
E\left[M_k^2 \mathbb{I}_{\{|M_k| > (n+1)\theta\}} \;\middle|\; \mathcal{F}_{k-1}\right]
\xrightarrow{P} 0$$
as $n \to \infty$. -/
theorem tendstoInMeasure_lindebergCondition (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 < θ) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ (1 / ((n : ℝ) + 1) ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          P[(fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 *
            Set.indicator {ω'' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω''|} 1 ω') |
            cbp.natFiltration (k - 1)] ω)
      atTop 0 := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ (1 / ((n : ℝ) + 1) ^ 2) *
    ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
      P[(fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 *
        Set.indicator {ω'' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω''|} 1 ω') |
        cbp.natFiltration (k - 1)] ω
  let Xpos : ℕ → Ω → ℝ := fun n ω ↦ max (X n ω) 0
  have hae_pos : ∀ n : ℕ, X n =ᵐ[P] Xpos n := by
    intro n
    have hall : ∀ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
        ∀ᵐ ω ∂P, 0 ≤ P[(fun ω' ↦ (hcrit.martingaleDiff k ω') ^ 2 *
          Set.indicator {ω'' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω''|} 1 ω') |
          cbp.natFiltration (k - 1)] ω := fun k _ ↦
      condExp_nonneg (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    have hall' := (Filter.eventually_all_finset (Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊)).mpr hall
    filter_upwards [hall'] with ω hω
    have hnn : 0 ≤ X n ω := mul_nonneg (by positivity) (Finset.sum_nonneg hω)
    exact (max_eq_left hnn).symm
  have hint_X : ∀ n : ℕ, Integrable (X n) P := fun n ↦
    (integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _
  have hlim_Xpos : Tendsto (fun n : ℕ ↦ ∫ ω, Xpos n ω ∂P) atTop (𝓝 0) := by
    refine (hcrit.tendsto_expectation_martingaleDiff_sq_indicator hT hθ).congr fun n ↦ ?_
    rw [← integral_congr_ae (hae_pos n)]
    dsimp only [X]
    have hint_Mk : ∀ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊, Integrable (fun ω ↦
        (hcrit.martingaleDiff k ω) ^ 2 *
          Set.indicator {ω' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω'|} 1 ω) P := fun k _ ↦
      integrable_mul_indicator_one (hcrit.memLp_martingaleDiff k).integrable_sq
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hcrit.measurable_martingaleDiff k)))
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun _ _ ↦ integrable_condExp),
      integral_finsetSum _ hint_Mk]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (integral_condExp (cbp.natFiltration.le (k - 1))).symm
  exact (tendstoInMeasure_of_tendsto_integral_nonneg
    (fun _ _ ↦ le_max_right _ _) (fun n ↦ (hint_X n).congr (hae_pos n)) hlim_Xpos).congr'
    (Eventually.of_forall fun n ↦ (hae_pos n).symm) EventuallyEq.rfl

end IsCriticalCBP

end Papers.arxiv_2112_09887
