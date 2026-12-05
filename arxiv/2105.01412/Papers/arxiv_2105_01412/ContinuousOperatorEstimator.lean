module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.Model
public import Papers.arxiv_2105_01412.OperatorEstimator
public import Papers.arxiv_2105_01412.HilbertOperatorConsistency

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous-Path Regression Operator Consistency (`a:continuoussetting`, `p:mainc1`)

Formalizes the continuous-path Hölder regularity assumptions (`a:continuoussetting`, with the
non-strict `≤` repair in part (a)) and Section 3 prediction consistency (`p:mainc1`) of the
single-truncated FPCA estimator `hatRho` when `H₂ = C(unitInterval, ℝ)` from Hörmann, Kuenzer,
and Rice (`arXiv:2105.01412v1`, L448–497, L1153–1240):

* `ContinuousErrorHolder`, `ContinuousOperatorHolder`, `ContinuousSetting` (`a:continuoussetting`),
  together with `continuousOperatorHolder_kernelIntegralOp` linking the integral-kernel remark.
* `empEpsX`, `hatCovEpsX_apply_eval`, `norm_hatCovEpsX_le_sup_empEpsX`: empirical error-covariate
  process `Z_n(t) = n⁻¹ ∑_{k < n} ε_k(t) X_k` and its operator-norm bound on `C(unitInterval, ℝ)`.
* `integral_sq_norm_empEpsX_sub_le` (`e:cepsxincrement`), `integral_sq_norm_empEpsX_zero_le`, and
  `integral_sup_norm_empEpsX_le` (`e:p4`): $O(n^{-\alpha/2})$ rate for `E[sup_t ‖Z_n(t)‖]`.
* `outOfSampleConsistent_hatRho_continuous`, `inSampleConsistent_hatRho_continuous`, and
  `predictionConsistency_hatRho_continuous` (`p:mainc1`): Assumption `a:consist` when
  `m_n → ∞` and `m_n = o(n^{\alpha/2})`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section ContinuousSettingAssumptions

/-- **Assumption `a:continuoussetting` (a) (with `≤` Hölder repair):**
the `C(unitInterval, ℝ)`-valued model errors `M.ε k` almost surely satisfy an `α`-Hölder
bound with identically distributed positive `L²` constants `M_k` independent of `M.X k`.
(The source text prints strict `<`, which fails on the diagonal `t = s`; `≤` is the valid
condition.) -/
def ContinuousErrorHolder
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (α : ℝ) : Prop :=
  ∃ M_k : ℤ → Ω → ℝ,
    (∀ k ω, 0 < M_k k ω) ∧
    (∀ k, Measurable (M_k k)) ∧
    (∀ k, MemLp (M_k k) 2 P) ∧
    (∀ k, IdentDistrib (M_k k) (M_k 0) P P) ∧
    (∀ k, IndepFun (M_k k) (M.X k) P) ∧
    (∀ k, ∀ᵐ ω ∂P, ∀ t s : unitInterval,
      |M.ε k ω t - M.ε k ω s| ≤ M_k k ω * |(t : ℝ) - (s : ℝ)| ^ α)

theorem continuousErrorHolder_iff
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (α : ℝ) :
    ContinuousErrorHolder M α ↔
      ∃ M_k : ℤ → Ω → ℝ,
        (∀ k ω, 0 < M_k k ω) ∧
        (∀ k, Measurable (M_k k)) ∧
        (∀ k, MemLp (M_k k) 2 P) ∧
        (∀ k, IdentDistrib (M_k k) (M_k 0) P P) ∧
        (∀ k, IndepFun (M_k k) (M.X k) P) ∧
        (∀ k, ∀ᵐ ω ∂P, ∀ t s : unitInterval,
          |M.ε k ω t - M.ε k ω s| ≤ M_k k ω * |(t : ℝ) - (s : ℝ)| ^ α) :=
  Iff.rfl

/-- **Assumption `a:continuoussetting` (b):**
a bounded linear regression operator `ρ : H₁ →L[ℝ] C(unitInterval, ℝ)` satisfies a uniform
`α`-Hölder bound `|ρ x t - ρ x s| ≤ M_ρ * ‖x‖ * |t - s|^α`. -/
def ContinuousOperatorHolder
    {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    (ρ : H₁ →L[ℝ] C(unitInterval, ℝ)) (α : ℝ) : Prop :=
  ∃ M_ρ : ℝ, 0 ≤ M_ρ ∧
    ∀ x : H₁, ∀ t s : unitInterval, |ρ x t - ρ x s| ≤ M_ρ * ‖x‖ * |(t : ℝ) - (s : ℝ)| ^ α

theorem continuousOperatorHolder_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    (ρ : H₁ →L[ℝ] C(unitInterval, ℝ)) (α : ℝ) :
    ContinuousOperatorHolder ρ α ↔
      ∃ M_ρ : ℝ, 0 ≤ M_ρ ∧
        ∀ x : H₁, ∀ t s : unitInterval,
          |ρ x t - ρ x s| ≤ M_ρ * ‖x‖ * |(t : ℝ) - (s : ℝ)| ^ α :=
  Iff.rfl

/-- Verification of `ContinuousOperatorHolder` for the continuous-kernel integral operator
`kernelIntegralOp` from the Integral-Kernel Remark (`L473–489`). -/
theorem continuousOperatorHolder_kernelIntegralOp (ρ : C(unitInterval × unitInterval, ℝ))
    {a : MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval)} {α : ℝ}
    (hρ : ∀ t s : unitInterval, ∀ᵐ u ∂(volume : Measure unitInterval),
      |ρ (t, u) - ρ (s, u)| ≤ a u * |(t : ℝ) - (s : ℝ)| ^ α) :
    ContinuousOperatorHolder (kernelIntegralOp ρ) α :=
  ⟨‖a‖, norm_nonneg a, fun x t s ↦ kernelIntegralOp_holder_remark ρ hρ x t s⟩

/-- **Assumption `a:continuoussetting` (`L448–465`):**
extends `HilbertSetting` for `H₂ = C(unitInterval, ℝ)` with Hölder regularity exponent
`0 < α ≤ 1`, error Hölder regularity `ContinuousErrorHolder`, and regression operator Hölder
regularity `ContinuousOperatorHolder`. -/
structure ContinuousSetting
    {H₁ Ω E : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) where
  /-- Underlying `HilbertSetting` assumptions (`a:hilbertsetting` and `a:errorind`). -/
  hs : HilbertSetting P μ M
  /-- Common Hölder continuity exponent `α ∈ (0, 1]`. -/
  α : ℝ
  /-- Strict positivity `0 < α`. -/
  hα_pos : 0 < α
  /-- Upper bound `α ≤ 1`. -/
  hα_le : α ≤ 1
  /-- Error Hölder regularity (`a:continuoussetting`(a), with `≤` repair). -/
  errHolder : ContinuousErrorHolder M α
  /-- Regression operator Hölder regularity (`a:continuoussetting`(b)). -/
  opHolder : ContinuousOperatorHolder hs.ρOp α

end ContinuousSettingAssumptions

section EmpEpsXBasic

variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- Empirical error-covariate process
`empEpsX M n ω t = n⁻¹ • ∑ k ∈ Finset.range n, M.ε k ω t • M.X k ω` in `H₁`. -/
noncomputable def empEpsX
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (n : ℕ) (ω : Ω) (t : unitInterval) : H₁ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω t • M.X (k : ℤ) ω

theorem empEpsX_def
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (n : ℕ) (ω : Ω) (t : unitInterval) :
    empEpsX M n ω t = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω t • M.X (k : ℤ) ω := by
  rfl

@[simp]
theorem empEpsX_zero
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (ω : Ω) (t : unitInterval) : empEpsX M 0 ω t = 0 := by
  simp [empEpsX_def]

theorem continuous_empEpsX
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (n : ℕ) (ω : Ω) : Continuous (empEpsX M n ω) := by
  change Continuous fun t ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω t • M.X (k : ℤ) ω
  refine Continuous.const_smul (continuous_finsetSum (Finset.range n) fun k _ ↦ ?_) _
  exact (M.ε (k : ℤ) ω).continuous.smul continuous_const

theorem measurable_sup_norm_empEpsX [SecondCountableTopology H₁]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (n : ℕ) :
    Measurable (fun ω ↦ ⨆ t : unitInterval, ‖empEpsX M n ω t‖) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have : Countable D := hDc.to_subtype
  obtain ⟨d₀, hd₀⟩ := hDd.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  have : Nonempty D := ⟨⟨d₀, hd₀.2⟩⟩
  have hsup_eq : ∀ ω : Ω,
      (⨆ t : unitInterval, ‖empEpsX M n ω t‖) = ⨆ d : D, ‖empEpsX M n ω d.1‖ := by
    intro ω
    have hbdd : BddAbove (Set.range fun t : unitInterval ↦ ‖empEpsX M n ω t‖) :=
      (isCompact_range (continuous_empEpsX M n ω).norm).bddAbove
    have hbddD : BddAbove (Set.range fun d : D ↦ ‖empEpsX M n ω d.1‖) :=
      hbdd.mono (Set.range_comp_subset_range (fun d : D ↦ d.1) fun t ↦ ‖empEpsX M n ω t‖)
    refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun d ↦ le_ciSup hbdd d.1)
    have hclosed :
        IsClosed {s : unitInterval | ‖empEpsX M n ω s‖ ≤ ⨆ d : D, ‖empEpsX M n ω d.1‖} :=
      isClosed_le (continuous_empEpsX M n ω).norm continuous_const
    exact (hDd.closure_eq ▸ hclosed.closure_subset_iff.mpr fun d hd ↦
      le_ciSup hbddD ⟨d, hd⟩) (Set.mem_univ t)
  simp_rw [hsup_eq]
  refine Measurable.iSup fun d ↦ ?_
  have hmeas : Measurable (fun ω ↦ empEpsX M n ω d.1) := by
    change Measurable fun ω ↦
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω d.1 • M.X (k : ℤ) ω
    refine Measurable.const_smul (Finset.measurable_fun_sum (Finset.range n) fun k _ ↦ ?_) _
    exact ((ContinuousMap.measurable_eval d.1).comp (M.measurable_ε k)).smul (M.measurable_X k)
  exact hmeas.norm

end EmpEpsXBasic

section EmpEpsXRates

variable {H₁ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))}

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [IsProbabilityMeasure P] in
theorem hatCovEpsX_apply_eval
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (n : ℕ) (ω : Ω) (v : H₁) (t : unitInterval) :
    hatCovEpsX M.ε M.X n ω v t = ⟪empEpsX M n ω t, v⟫_ℝ := by
  rw [hatCovEpsX_apply, empEpsX_def, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, inner_smul_left, sum_inner,
    RCLike.conj_to_real]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [IsProbabilityMeasure P] in
theorem norm_hatCovEpsX_le_sup_empEpsX
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (n : ℕ) (ω : Ω) :
    ‖hatCovEpsX M.ε M.X n ω‖ ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖ := by
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦ ‖empEpsX M n ω t‖) :=
    (isCompact_range (continuous_empEpsX M n ω).norm).bddAbove
  have hsup_nn : 0 ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖ :=
    (norm_nonneg _).trans (le_ciSup hbdd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hsup_nn fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hsup_nn (norm_nonneg v))).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, hatCovEpsX_apply_eval]
  exact (abs_real_inner_le_norm (empEpsX M n ω t) v).trans
    (mul_le_mul_of_nonneg_right (le_ciSup hbdd t) (norm_nonneg v))

private lemma integrable_norm_sq_of_memLp_four_cont {α G : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsFiniteMeasure Q] [NormedAddCommGroup G] {Z : α → G} (hZ : MemLp Z 4 Q) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) Q :=
  ((hZ.mono_exponent (p := 2) (by norm_num)).integrable_norm_rpow (by norm_num)
    (by norm_num)).congr (Eventually.of_forall fun _ ↦ by simp)

private lemma integrable_norm_pow_four_of_memLp_four_cont {α G : Type*} [MeasurableSpace α]
    {Q : Measure α} [NormedAddCommGroup G] {Z : α → G} (hZ : MemLp Z 4 Q) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 4) Q := by
  simpa using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integrable_linear_eval_mul_inner (hs : HilbertSetting P μ M)
    (L : C(unitInterval, ℝ) →L[ℝ] ℝ) (k l : ℕ) :
    Integrable (fun ω ↦
      L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) P := by
  have hmeas : Measurable (fun ω ↦
      L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) :=
    ((L.continuous.measurable.comp (M.measurable_ε k)).mul
      (L.continuous.measurable.comp (M.measurable_ε l))).mul
      (continuous_inner.measurable.comp ((M.measurable_X k).prodMk (M.measurable_X l)))
  let C4 : ℝ := max 1 (‖L‖ ^ 4)
  have hdom : Integrable (fun ω ↦ C4 * (‖M.ε (k : ℤ) ω‖ ^ 4 + ‖M.ε (l : ℤ) ω‖ ^ 4) +
      (‖M.X (k : ℤ) ω‖ ^ 4 + ‖M.X (l : ℤ) ω‖ ^ 4)) P :=
    (((integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_ε_four k)).add
      (integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_ε_four l))).const_mul C4).add
      ((integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_X_four k)).add
        (integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_X_four l)))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hL1 : |L (M.ε (k : ℤ) ω)| ≤ ‖L‖ * ‖M.ε (k : ℤ) ω‖ := L.le_opNorm _
  have hL2 : |L (M.ε (l : ℤ) ω)| ≤ ‖L‖ * ‖M.ε (l : ℤ) ω‖ := L.le_opNorm _
  have hX : |⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ| ≤ ‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖ :=
    abs_real_inner_le_norm _ _
  have hmul : |L (M.ε (k : ℤ) ω)| * |L (M.ε (l : ℤ) ω)| *
      |⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ| ≤
      ‖L‖ ^ 2 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) *
        (‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖) := by
    have := mul_le_mul (mul_le_mul hL1 hL2 (abs_nonneg _) (by positivity)) hX
      (abs_nonneg _) (by positivity)
    linarith [show (‖L‖ * ‖M.ε (k : ℤ) ω‖) * (‖L‖ * ‖M.ε (l : ℤ) ω‖) =
      ‖L‖ ^ 2 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) by ring]
  have h1 : ‖L‖ ^ 2 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) *
      (‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖) ≤
      (‖L‖ ^ 4 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) ^ 2 +
        (‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖) ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖L‖ ^ 2 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) -
      ‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖)]
  have h2 : ‖L‖ ^ 4 * (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖) ^ 2 ≤
      C4 * ((‖M.ε (k : ℤ) ω‖ ^ 4 + ‖M.ε (l : ℤ) ω‖ ^ 4) / 2) := by
    refine mul_le_mul (le_max_right _ _) ?_ (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖M.ε (k : ℤ) ω‖ ^ 2 - ‖M.ε (l : ℤ) ω‖ ^ 2)]
  have h3 : (‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖) ^ 2 ≤
      (‖M.X (k : ℤ) ω‖ ^ 4 + ‖M.X (l : ℤ) ω‖ ^ 4) / 2 := by
    nlinarith [sq_nonneg (‖M.X (k : ℤ) ω‖ ^ 2 - ‖M.X (l : ℤ) ω‖ ^ 2)]
  have hnn : 0 ≤ C4 * (‖M.ε (k : ℤ) ω‖ ^ 4 + ‖M.ε (l : ℤ) ω‖ ^ 4) +
      (‖M.X (k : ℤ) ω‖ ^ 4 + ‖M.X (l : ℤ) ω‖ ^ 4) := by positivity
  linarith

private lemma integral_sq_norm_avg_linearEval_eq (hs : HilbertSetting P μ M)
    (L : C(unitInterval, ℝ) →L[ℝ] ℝ) (n : ℕ) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, L (M.ε (k : ℤ) ω) • M.X (k : ℤ) ω‖ ^ 2 ∂P =
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
        ∫ ω, L (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsq : ∀ ω : Ω,
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, L (M.ε (k : ℤ) ω) • M.X (k : ℤ) ω‖ ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hsq]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦
    MeasureTheory.integrable_finsetSum _ fun l _ ↦ integrable_linear_eval_mul_inner hs L k l]
  have hoff : ∀ k l : ℕ, k < l →
      ∫ ω, L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ∂P = 0 := by
    intro k l hkl
    let g : H₁ × H₁ × C(unitInterval, ℝ) → ℝ := fun p ↦ L p.2.2 * ⟪p.1, p.2.1⟫_ℝ
    have hg_meas : Measurable g :=
      (L.continuous.measurable.comp (measurable_snd.comp measurable_snd)).mul
        (continuous_inner.measurable.comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have hY_meas : Measurable (fun ω ↦ (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) :=
      (M.measurable_X k).prodMk ((M.measurable_X l).prodMk (M.measurable_ε k))
    have hind : IndepFun (fun ω ↦ L (M.ε (l : ℤ) ω))
        (fun ω ↦ g (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) P :=
      (hs.errorIndep.indep_ε_gt_pair (Int.ofNat_lt.mpr hkl)).comp L.continuous.measurable hg_meas
    have hm1 : Measurable (fun ω ↦ L (M.ε (l : ℤ) ω)) :=
      L.continuous.measurable.comp (M.measurable_ε l)
    have hm2 : Measurable (fun ω ↦ g (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) :=
      hg_meas.comp hY_meas
    have hmean0 : ∫ ω, L (M.ε (l : ℤ) ω) ∂P = 0 := by
      rw [L.integral_comp_comm ((hs.memLp_ε_four l).integrable (by norm_num)),
        ((isErrorIndep_iff M).mp hs.errorIndep).1 l |>.2, map_zero]
    have hmul_eq : (fun ω ↦ L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) *
          ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) =
        fun ω ↦ L (M.ε (l : ℤ) ω) * g (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω) :=
      funext fun ω ↦ by dsimp only [g]; ring
    rw [hmul_eq, hind.integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable
      hm2.aestronglyMeasurable, hmean0, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ integrable_linear_eval_mul_inner hs L k l,
    Finset.sum_eq_single k]
  · simp_rw [real_inner_self_eq_norm_sq, sq]
  · intro l _ hlk
    rcases lt_or_gt_of_ne hlk with hlt | hgt
    · rw [show (fun ω ↦ L (M.ε (k : ℤ) ω) * L (M.ε (l : ℤ) ω) *
            ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) =
          fun ω ↦ L (M.ε (l : ℤ) ω) * L (M.ε (k : ℤ) ω) *
            ⟪M.X (l : ℤ) ω, M.X (k : ℤ) ω⟫_ℝ from
        funext fun ω ↦ by rw [real_inner_comm (M.X _ ω)]; ring]
      exact hoff l k hlt
    · exact hoff k l hgt
  · exact fun h ↦ absurd hk h

theorem integral_sq_norm_empEpsX_zero_le (hs : HilbertSetting P μ M) (n : ℕ) :
    ∫ ω, ‖empEpsX M n ω 0‖ ^ 2 ∂P ≤
      (n : ℝ)⁻¹ * (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let ev0 : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ 0
  have heq : (fun ω ↦ ‖empEpsX M n ω 0‖ ^ 2) = fun ω ↦
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ev0 (M.ε (k : ℤ) ω) • M.X (k : ℤ) ω‖ ^ 2 := rfl
  rw [heq, integral_sq_norm_avg_linearEval_eq hs ev0 n]
  have hterm : ∀ k ∈ Finset.range n,
      ∫ ω, ev0 (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P ≤
        (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := fun k _ ↦ by
    have hint_k : Integrable (fun ω ↦ ‖M.ε (k : ℤ) ω‖ ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) P :=
      ((hs.errorIndep.indep_ε_X k).comp (measurable_norm.pow_const 2)
        (measurable_norm.pow_const 2)).integrable_mul
        (integrable_norm_sq_of_memLp_four_cont (hs.memLp_ε_four k))
        (integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k))
    have hpt : ∀ ω, ev0 (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ≤
        ‖M.ε (k : ℤ) ω‖ ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 := fun ω ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (ev0 (M.ε (k : ℤ) ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) ((M.ε (k : ℤ) ω).norm_coe_le_norm 0) 2
    have hind_eq : ∫ ω, ‖M.ε (k : ℤ) ω‖ ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P =
        (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
      have hm1 := ((hs.errorIndep.indep_ε_X k).comp (measurable_norm.pow_const 2)
        (measurable_norm.pow_const 2)).integral_fun_mul_eq_mul_integral
        ((M.measurable_ε k).norm.pow_const 2).aestronglyMeasurable
        ((M.measurable_X k).norm.pow_const 2).aestronglyMeasurable
      simp only [Function.comp_apply] at hm1
      have hε_eq : ∫ ω, ‖M.ε (k : ℤ) ω‖ ^ 2 ∂P = ∫ ω, ‖M.εstar ω‖ ^ 2 ∂P := by
        simpa only [Function.comp_apply] using
          ((M.identDistrib_ε k).comp (measurable_norm.pow_const 2)).integral_eq
      have hX_eq : ∫ ω, ‖M.X (k : ℤ) ω‖ ^ 2 ∂P = ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := by
        simpa only [Function.comp_apply] using
          ((M.stationary_X k).comp (measurable_norm.pow_const 2)).integral_eq
      rw [hm1, hε_eq, hX_eq]
    rw [← hind_eq]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hint_k
      (Eventually.of_forall hpt)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
        ∫ ω, ev0 (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ((∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P))) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
        field_simp

/-- **Equation (``)**: second-moment increment bound for the empirical
error-covariate process `empEpsX`:
`E‖Z_n(t) - Z_n(s)‖² ≤ n⁻¹ (E M₀²) (E‖X‖²) |t - s|^{2α}`. -/
theorem integral_sq_norm_empEpsX_sub_le (hs : HilbertSetting P μ M) {α : ℝ}
    {M_k : ℤ → Ω → ℝ}
    (hM_meas : ∀ k, Measurable (M_k k)) (hM_lp : ∀ k, MemLp (M_k k) 2 P)
    (hM_id : ∀ k, IdentDistrib (M_k k) (M_k 0) P P)
    (hM_indep : ∀ k, IndepFun (M_k k) (M.X k) P)
    (hM_hold : ∀ k, ∀ᵐ ω ∂P, ∀ t s : unitInterval,
      |M.ε k ω t - M.ε k ω s| ≤ M_k k ω * |(t : ℝ) - (s : ℝ)| ^ α)
    (n : ℕ) (t s : unitInterval) :
    ∫ ω, ‖empEpsX M n ω t - empEpsX M n ω s‖ ^ 2 ∂P ≤
      (n : ℝ)⁻¹ * (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
        |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let evDiff : C(unitInterval, ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ t - ContinuousMap.evalCLM ℝ s
  have heq : (fun ω ↦ ‖empEpsX M n ω t - empEpsX M n ω s‖ ^ 2) = fun ω ↦
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, evDiff (M.ε (k : ℤ) ω) • M.X (k : ℤ) ω‖ ^ 2 := by
    ext ω
    congr 2
    simp only [empEpsX_def, evDiff, sub_apply, ContinuousMap.evalCLM_apply, sub_smul,
      Finset.sum_sub_distrib, smul_sub]
  rw [heq, integral_sq_norm_avg_linearEval_eq hs evDiff n]
  have hterm : ∀ k ∈ Finset.range n,
      ∫ ω, evDiff (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P ≤
        (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
          |(t : ℝ) - (s : ℝ)| ^ (2 * α) := fun k _ ↦ by
    have hM2_int : Integrable (fun ω ↦ M_k (k : ℤ) ω ^ 2) P :=
      ((hM_lp k).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have hX2_int : Integrable (fun ω ↦ ‖M.X (k : ℤ) ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k)
    have hind_sq : IndepFun (fun ω ↦ M_k (k : ℤ) ω ^ 2) (fun ω ↦ ‖M.X (k : ℤ) ω‖ ^ 2) P :=
      (hM_indep k).comp (measurable_id.pow_const 2) (measurable_norm.pow_const 2)
    have hint_prod : Integrable (fun ω ↦ M_k (k : ℤ) ω ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) P :=
      hind_sq.integrable_mul hM2_int hX2_int
    have hae : (fun ω ↦ evDiff (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ |(t : ℝ) - (s : ℝ)| ^ (2 * α) * (M_k (k : ℤ) ω ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) := by
      filter_upwards [hM_hold k] with ω hω
      have hsq_le : evDiff (M.ε (k : ℤ) ω) ^ 2 ≤
          |(t : ℝ) - (s : ℝ)| ^ (2 * α) * M_k (k : ℤ) ω ^ 2 := by
        simp only [evDiff, sub_apply, ContinuousMap.evalCLM_apply]
        rw [← sq_abs (M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hω t s) 2
        rw [mul_pow, ← Real.rpow_natCast (|(t : ℝ) - (s : ℝ)| ^ α) 2,
          ← Real.rpow_mul (abs_nonneg _), show (α * ((2 : ℕ) : ℝ)) = 2 * α by push_cast; ring] at h1
        exact h1.trans_eq (mul_comm _ _)
      nlinarith [sq_nonneg ‖M.X (k : ℤ) ω‖]
    have hind_eq : ∫ ω, M_k (k : ℤ) ω ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P =
        (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
      have hm1 := hind_sq.integral_fun_mul_eq_mul_integral
        ((hM_meas k).pow_const 2).aestronglyMeasurable
        ((M.measurable_X k).norm.pow_const 2).aestronglyMeasurable
      have hM_eq : ∫ ω, M_k (k : ℤ) ω ^ 2 ∂P = ∫ ω, M_k 0 ω ^ 2 ∂P := by
        simpa only [Function.comp_apply, id_eq] using
          ((hM_id k).comp (measurable_id.pow_const 2)).integral_eq
      have hX_eq : ∫ ω, ‖M.X (k : ℤ) ω‖ ^ 2 ∂P = ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := by
        simpa only [Function.comp_apply] using
          ((M.stationary_X k).comp (measurable_norm.pow_const 2)).integral_eq
      rw [hm1, hM_eq, hX_eq]
    calc ∫ ω, evDiff (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P
        ≤ ∫ ω, |(t : ℝ) - (s : ℝ)| ^ (2 * α) *
            (M_k (k : ℤ) ω ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
            (hint_prod.const_mul _) hae
      _ = (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
            |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by rw [integral_const_mul, hind_eq]; ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n,
        ∫ ω, evDiff (M.ε (k : ℤ) ω) ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ((∫ ω, M_k 0 ω ^ 2 ∂P) *
          (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) * |(t : ℝ) - (s : ℝ)| ^ (2 * α))) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
          |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by field_simp

private lemma memLp_empEpsX_apply (hs : HilbertSetting P μ M) (n : ℕ) (t : unitInterval) :
    MemLp (fun ω ↦ empEpsX M n ω t) 2 P := by
  have hεX : ∀ k : ℕ, MemLp (fun ω ↦ M.ε (k : ℤ) ω t • M.X (k : ℤ) ω) 2 P := fun k ↦ by
    have hm : Measurable (fun ω ↦ M.ε (k : ℤ) ω t • M.X (k : ℤ) ω) :=
      ((ContinuousMap.measurable_eval t).comp (M.measurable_ε k)).smul (M.measurable_X k)
    have hsq : Integrable (fun ω ↦ ‖M.ε (k : ℤ) ω t • M.X (k : ℤ) ω‖ ^ 2) P := by
      have hind : Integrable (fun ω ↦ ‖M.ε (k : ℤ) ω‖ ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2) P :=
        ((hs.errorIndep.indep_ε_X k).comp (measurable_norm.pow_const 2)
          (measurable_norm.pow_const 2)).integrable_mul
          (integrable_norm_sq_of_memLp_four_cont (hs.memLp_ε_four k))
          (integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k))
      refine hind.mono' (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((M.ε (k : ℤ) ω).norm_coe_le_norm t) 2) (sq_nonneg _)
    exact (memLp_norm_iff hm.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq hm.norm.aestronglyMeasurable).mpr hsq)
  have hsum : MemLp (fun ω ↦ ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω t • M.X (k : ℤ) ω) 2 P := by
    induction n with
    | zero => simp
    | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hεX m)
  change MemLp ((n : ℝ)⁻¹ • fun ω ↦ ∑ k ∈ Finset.range n, M.ε (k : ℤ) ω t • M.X (k : ℤ) ω) 2 P
  exact hsum.const_smul (n : ℝ)⁻¹

private lemma integral_norm_le_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf h1
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private noncomputable def unitGridPt (D i : ℕ) : unitInterval :=
  ⟨min 1 ((i : ℝ) / (D : ℝ)), le_min zero_le_one (by positivity), min_le_left _ _⟩

private lemma unitGridPt_zero (D : ℕ) : unitGridPt D 0 = 0 := by
  ext; simp [unitGridPt]

private lemma coe_unitGridPt_of_le {D i : ℕ} (hD : 1 ≤ D) (hi : i ≤ D) :
    (unitGridPt D i : ℝ) = (i : ℝ) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact min_eq_right ((div_le_one hDpos).mpr (by exact_mod_cast hi))

theorem integrable_sup_norm_empEpsX (hs : HilbertSetting P μ M) (n : ℕ) :
    Integrable (fun ω ↦ ⨆ t : unitInterval, ‖empEpsX M n ω t‖) P := by
  have hterm : ∀ k : ℕ, Integrable (fun ω ↦ ‖M.ε (k : ℤ) ω‖ * ‖M.X (k : ℤ) ω‖) P := fun k ↦ by
    have hε2 := integrable_norm_sq_of_memLp_four_cont (hs.memLp_ε_four k)
    have hX2 := integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k)
    have hm : Measurable (fun ω ↦ ‖M.ε (k : ℤ) ω‖ * ‖M.X (k : ℤ) ω‖) :=
      (M.measurable_ε k).norm.mul (M.measurable_X k).norm
    refine (hε2.add hX2).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖M.ε (k : ℤ) ω‖ - ‖M.X (k : ℤ) ω‖)]
  have hdom : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ‖M.ε (k : ℤ) ω‖ * ‖M.X (k : ℤ) ω‖) P :=
    (MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦ hterm k).const_mul _
  refine hdom.mono' (measurable_sup_norm_empEpsX M n).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg ((norm_nonneg _).trans (norm_hatCovEpsX_le_sup_empEpsX M n ω))]
  refine ciSup_le fun t ↦ ?_
  rw [empEpsX_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((M.ε (k : ℤ) ω).norm_coe_le_norm t) (norm_nonneg _)

/-- **Equation (``)**: expected sup-norm rate
`E[sup_{t ∈ [0,1]} ‖Z_n(t)‖] = O(n^{-α/2})` for `n ≥ 1`. -/
theorem integral_sup_norm_empEpsX_le (hs : HilbertSetting P μ M) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (herr : ContinuousErrorHolder M α) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (⨆ t : unitInterval, ‖empEpsX M n ω t‖) ∂P ≤ C * (n : ℝ) ^ (-(α / 2)) := by
  obtain ⟨M_k, hM_pos, hM_meas, hM_lp, hM_id, hM_indep, hM_hold⟩ := herr
  let C_0 : ℝ := Real.sqrt ((∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P))
  let C_1 : ℝ := Real.sqrt ((∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P))
  let C_2 : ℝ := (∫ ω, M_k 0 ω ∂P) * (∫ ω, ‖M.Xstar ω‖ ∂P)
  refine ⟨C_0 + 2 * C_1 + C_2, fun n hn ↦ ?_⟩
  let D : ℕ := Nat.sqrt n + 1
  have hD1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_lt_D : Real.sqrt n < (D : ℝ) := by
    rw [Real.sqrt_lt' hD_pos]
    exact_mod_cast (by change n < (Nat.sqrt n + 1) ^ 2; simpa [sq] using Nat.lt_succ_sqrt' n)
  have hD_le_two_sqrt : (D : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
    have h2 : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
    have hD_eq : (D : ℝ) = (Nat.sqrt n : ℝ) + 1 := by push_cast [D]; rfl
    linarith
  have hD_rpow : (D : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(α / 2)) := by
    have hsqrt_pow : Real.sqrt n ^ (-α) = (n : ℝ) ^ (-(α / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [← hsqrt_pow]
    exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hn_pos) hsqrt_lt_D.le
      (neg_nonpos.mpr hα_pos.le)
  have hn_rpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(α / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hae_hold : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ∀ t s : unitInterval,
      |M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s| ≤ M_k (k : ℤ) ω * |(t : ℝ) - (s : ℝ)| ^ α := by
    simp_rw [← Finset.mem_coe]
    exact (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun k _ ↦ hM_hold (k : ℤ)
  have hae_bound : ∀ᵐ ω ∂P,
      (⨆ t : unitInterval, ‖empEpsX M n ω t‖) ≤
        ‖empEpsX M n ω 0‖ +
          ∑ j ∈ Finset.range D,
            ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖ +
          (D : ℝ) ^ (-α) *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖) := by
    filter_upwards [hae_hold] with ω hω
    refine ciSup_le fun t ↦ ?_
    let i : ℕ := Nat.floor ((t : ℝ) * D)
    have hi_le : i ≤ D := Nat.floor_le_of_le (by nlinarith [t.2.2])
    have hi_dist : |(t : ℝ) - (unitGridPt D i : ℝ)| ≤ (D : ℝ)⁻¹ := by
      rw [coe_unitGridPt_of_le hD1 hi_le]
      have hfl1 : (i : ℝ) ≤ (t : ℝ) * D := Nat.floor_le (mul_nonneg t.2.1 hD_pos.le)
      have hfl2 : (t : ℝ) * D < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hD_pos).mpr hfl1)),
        sub_le_iff_le_add, inv_eq_one_div, ← add_div, le_div_iff₀ hD_pos]
      linarith [hfl2]
    have hgrid_tel : ‖empEpsX M n ω (unitGridPt D i)‖ ≤ ‖empEpsX M n ω 0‖ +
        ∑ j ∈ Finset.range D,
          ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖ := by
      have hdiff : empEpsX M n ω (unitGridPt D i) - empEpsX M n ω 0 =
          ∑ j ∈ Finset.range i,
            (empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)) := by
        rw [Finset.sum_range_sub (fun j ↦ empEpsX M n ω (unitGridPt D j)), unitGridPt_zero]
      have htri := norm_le_norm_add_norm_sub' (empEpsX M n ω (unitGridPt D i)) (empEpsX M n ω 0)
      have hsum_i := (norm_sum_le (Finset.range i) fun j ↦
        empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi_le)
          fun _ _ _ ↦ norm_nonneg _)
      rw [← hdiff] at hsum_i
      linarith
    have hrem : ‖empEpsX M n ω t - empEpsX M n ω (unitGridPt D i)‖ ≤
        (D : ℝ) ^ (-α) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖) := by
      have hsub_eq : empEpsX M n ω t - empEpsX M n ω (unitGridPt D i) =
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
            (M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω (unitGridPt D i)) • M.X (k : ℤ) ω := by
        simp_rw [empEpsX_def, sub_smul, Finset.sum_sub_distrib, smul_sub]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hrpow : |(t : ℝ) - (unitGridPt D i : ℝ)| ^ α ≤ (D : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hD_pos.le, ← Real.inv_rpow hD_pos.le]
        exact Real.rpow_le_rpow (abs_nonneg _) hi_dist hα_pos.le
      have hsum_bd : ‖∑ k ∈ Finset.range n,
            (M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω (unitGridPt D i)) • M.X (k : ℤ) ω‖ ≤
          (D : ℝ) ^ (-α) * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖ := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := mul_le_mul_of_nonneg_right (hω k hk t (unitGridPt D i))
          (norm_nonneg (M.X (k : ℤ) ω))
        have h2 := mul_le_mul_of_nonneg_right hrpow
          (mul_nonneg (hM_pos (k : ℤ) ω).le (norm_nonneg (M.X (k : ℤ) ω)))
        exact (h1.trans_eq (by ring)).trans h2
      exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (by ring)
    exact (norm_le_norm_add_norm_sub' (empEpsX M n ω t) (empEpsX M n ω (unitGridPt D i))).trans
      (by linarith)
  have hint_prod : ∀ k : ℕ, Integrable (fun ω ↦ M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖) P := fun k ↦
    ((hM_indep (k : ℤ)).comp measurable_id measurable_norm).integrable_mul
      ((hM_lp (k : ℤ)).integrable one_le_two)
      (((hs.memLp_X_four (k : ℤ)).integrable (by norm_num)).norm)
  have hint_grid : ∀ j : ℕ, Integrable (fun ω ↦
      ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖) P := fun j ↦
    ((memLp_empEpsX_apply hs n (unitGridPt D (j + 1))).sub
      (memLp_empEpsX_apply hs n (unitGridPt D j))).norm.integrable one_le_two
  have hint_grid_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.range D,
      ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖) P :=
    MeasureTheory.integrable_finsetSum (Finset.range D) fun j _ ↦ hint_grid j
  have hint_rem : Integrable (fun ω ↦ (D : ℝ) ^ (-α) *
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖)) P :=
    ((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦ hint_prod k).const_mul
      (n : ℝ)⁻¹).const_mul ((D : ℝ) ^ (-α))
  have hint_12 : Integrable (fun ω ↦ ‖empEpsX M n ω 0‖ + ∑ j ∈ Finset.range D,
      ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖) P :=
    ((memLp_empEpsX_apply hs n 0).norm.integrable one_le_two).add hint_grid_sum
  have hint_rhs : Integrable (fun ω ↦ ‖empEpsX M n ω 0‖ +
      ∑ j ∈ Finset.range D,
        ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖ +
      (D : ℝ) ^ (-α) *
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖)) P :=
    hint_12.add hint_rem
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ by
    have hbdd : BddAbove (Set.range fun t : unitInterval ↦ ‖empEpsX M n ω t‖) :=
      (isCompact_range (continuous_empEpsX M n ω).norm).bddAbove
    exact (norm_nonneg _).trans (le_ciSup hbdd 0)) hint_rhs hae_bound
  rw [integral_add hint_12 hint_rem,
    integral_add ((memLp_empEpsX_apply hs n 0).norm.integrable one_le_two) hint_grid_sum,
    MeasureTheory.integral_finsetSum (Finset.range D) fun j _ ↦ hint_grid j,
    integral_const_mul, integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range n) fun k _ ↦ hint_prod k] at hmono
  have hterm0 : ∫ ω, ‖empEpsX M n ω 0‖ ∂P ≤ C_0 * (n : ℝ) ^ (-(α / 2)) := by
    have hsqrt_rpow : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    have h1' : ∫ ω, ‖empEpsX M n ω 0‖ ∂P ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * C_0 := by
      have hle := (integral_norm_le_sqrt_integral_sq (memLp_empEpsX_apply hs n 0).norm).trans
        (Real.sqrt_le_sqrt (integral_sq_norm_empEpsX_zero_le hs n))
      rw [mul_assoc (n : ℝ)⁻¹, Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv,
        hsqrt_rpow] at hle
      exact hle
    exact h1'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hn_rpow (Real.sqrt_nonneg _))
  have hterm_grid : ∀ j ∈ Finset.range D,
      ∫ ω, ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖ ∂P ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (D : ℝ) ^ (-α) * C_1 := fun j hj ↦ by
    have hj_lt : j < D := Finset.mem_range.mp hj
    have h2 := (integral_norm_le_sqrt_integral_sq
      ((memLp_empEpsX_apply hs n (unitGridPt D (j + 1))).sub
        (memLp_empEpsX_apply hs n (unitGridPt D j))).norm).trans
      (Real.sqrt_le_sqrt (integral_sq_norm_empEpsX_sub_le hs hM_meas hM_lp hM_id hM_indep
        hM_hold n (unitGridPt D (j + 1)) (unitGridPt D j)))
    have hdist : |(unitGridPt D (j + 1) : ℝ) - (unitGridPt D j : ℝ)| = (D : ℝ)⁻¹ := by
      rw [coe_unitGridPt_of_le hD1 (by omega), coe_unitGridPt_of_le hD1 (by omega)]
      have heq_sub : ((j + 1 : ℕ) : ℝ) / (D : ℝ) - (j : ℝ) / (D : ℝ) = (D : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      rw [heq_sub, abs_of_nonneg (inv_nonneg.mpr hD_pos.le)]
    rw [hdist, Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le,
      show -(2 * α) = (-α) * (2 : ℕ) by push_cast; ring, Real.rpow_mul hD_pos.le,
      Real.rpow_natCast] at h2
    have h2' : Real.sqrt ((n : ℝ)⁻¹ * (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
        ((D : ℝ) ^ (-α)) ^ 2) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (D : ℝ) ^ (-α) * C_1 := by
      rw [show (n : ℝ)⁻¹ * (∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) *
            ((D : ℝ) ^ (-α)) ^ 2 =
          ((n : ℝ)⁻¹ * ((D : ℝ) ^ (-α)) ^ 2) *
            ((∫ ω, M_k 0 ω ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv,
        Real.sqrt_sq (by positivity),
        show (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]]
    exact h2.trans_eq h2'
  have hsum_grid : ∑ j ∈ Finset.range D,
        ∫ ω, ‖empEpsX M n ω (unitGridPt D (j + 1)) - empEpsX M n ω (unitGridPt D j)‖ ∂P ≤
      2 * C_1 * (n : ℝ) ^ (-(α / 2)) := by
    have h1 := Finset.sum_le_sum hterm_grid
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hD_prod : (D : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      calc (D : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (2 * Real.sqrt n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hD_le_two_sqrt (by positivity)
        _ = 2 := by
            rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn_pos]
            norm_num
    calc ∑ j ∈ Finset.range D, _
        ≤ ((D : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (D : ℝ) ^ (-α) * C_1 := h1.trans_eq (by ring)
      _ ≤ 2 * (n : ℝ) ^ (-(α / 2)) * C_1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hD_prod hD_rpow (by positivity)
            (by positivity)) (Real.sqrt_nonneg _)
      _ = 2 * C_1 * (n : ℝ) ^ (-(α / 2)) := by ring
  have hterm_rem : (D : ℝ) ^ (-α) *
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖ ∂P) ≤
      C_2 * (n : ℝ) ^ (-(α / 2)) := by
    have hind_k : ∀ k ∈ Finset.range n,
        ∫ ω, M_k (k : ℤ) ω * ‖M.X (k : ℤ) ω‖ ∂P = C_2 := fun k _ ↦ by
      have hm1 := ((hM_indep (k : ℤ)).comp measurable_id
        measurable_norm).integral_fun_mul_eq_mul_integral
        (hM_meas (k : ℤ)).aestronglyMeasurable
        (M.measurable_X (k : ℤ)).norm.aestronglyMeasurable
      simp only [Function.comp_apply, id_eq] at hm1
      have hX_eq : ∫ ω, ‖M.X (k : ℤ) ω‖ ∂P = ∫ ω, ‖M.Xstar ω‖ ∂P := by
        simpa only [Function.comp_apply] using
          ((M.stationary_X (k : ℤ)).comp measurable_norm).integral_eq
      rw [hm1, (hM_id (k : ℤ)).integral_eq, hX_eq]
    rw [Finset.sum_congr rfl hind_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hD_rpow (mul_nonneg (integral_nonneg fun ω ↦ (hM_pos 0 ω).le)
      (integral_nonneg fun _ ↦ norm_nonneg _))
  exact hmono.trans (by linarith)

end EmpEpsXRates

section MainPropositionC1

variable {H₁ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))}

private lemma countable_of_orthonormal_cont {B H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] {b : B → H} (hb : Orthonormal ℝ b) :
    Countable B := by
  have hdist : Pairwise fun i j : B ↦ 1 ≤ dist (b i) (b j) := fun i j hij ↦ by
    by_contra hlt
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    linarith [pow_lt_pow_left₀ (not_le.mp hlt) dist_nonneg two_ne_zero]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  let φ : B → D := fun i ↦ ⟨_, (hDd.inter_open_nonempty (Metric.ball (b i) (1 / 2))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))).some_mem.2⟩
  exact Function.Injective.countable fun i j hij ↦ by
    by_contra hne
    have hball : ∀ k, dist (φ k : H) (b k) < 1 / 2 := fun k ↦ Metric.mem_ball.mp
      (hDd.inter_open_nonempty (Metric.ball (b k) (1 / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))).some_mem.1
    have hi := dist_comm (φ i : H) (b i) ▸ hball i
    rw [congrArg Subtype.val hij] at hi
    linarith [dist_triangle (b i) (φ j : H) (b j), hball j, hdist hne]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] in
private lemma norm_sq_sub_finiteRankOrthoProj_eigvec_cont {T : H₁ →L[ℝ] H₁}
    (d : T.PositiveSpectralDecomposition) (K : ℕ) (x : H₁) :
    ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K)) x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j ∈ Finset.range K, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
  classical
  let J := (Finset.range K).filter (fun j : ℕ ↦ (j : ℕ∞) < d.rankPos)
  have hpyth := ContinuousLinearMap.norm_sq_finiteRankOrthoProj_add_norm_sq_sub
    (J := J) d.eigvec_ortho (fun j hj ↦ d.eigvec_norm j (Finset.mem_filter.mp hj).2) x
  have hfilt : ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K) =
      ContinuousLinearMap.finiteRankOrthoProj d.eigvec J := by
    rw [ContinuousLinearMap.finiteRankOrthoProj_def, ContinuousLinearMap.finiteRankOrthoProj_def]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩)]; ext; simp
  have hproj_sq : ‖ContinuousLinearMap.finiteRankOrthoProj d.eigvec J x‖ ^ 2 =
      ∑ j ∈ Finset.range K, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.finiteRankOrthoProj_apply, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [inner_smul_right, d.eigvec_ortho hkj.symm, mul_zero]) (fun h ↦ absurd hj h),
        inner_smul_right, real_inner_self_eq_norm_sq,
        d.eigvec_norm j (Finset.mem_filter.mp hj).2, one_pow, mul_one, ← sq]]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩),
      inner_zero_left, zero_pow two_ne_zero]
  rw [hfilt]; linarith

private lemma exists_spectral_tail_with_gap_cont (hs : HilbertSetting P μ M)
    (hpop0 : popCovX hs ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (d : (popCovX hs).PositiveSpectralDecomposition),
      1 ≤ K ∧ 0 < d.eigval (K - 1) ∧ d.eigval K < d.eigval (K - 1) ∧
      ∫ ω, ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K))
        (M.Xstar ω)‖ ^ 2 ∂P < η := by
  classical
  obtain ⟨d⟩ := ContinuousLinearMap.exists_positiveSpectralDecomposition
    (isCompactOperator_popCovX hs) (isPositive_popCovX hs)
  let Ipos := {i : ℕ // (i : ℕ∞) < d.rankPos}
  let s : Set H₁ := Set.range fun i : Ipos ↦ d.eigvec i.1
  have hs_ortho : Orthonormal ℝ ((↑) : s → H₁) :=
    ⟨fun ⟨_, i, rfl⟩ ↦ d.eigvec_norm i.1 i.2, fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne ↦
      d.eigvec_ortho fun hij ↦ hne (Subtype.ext (congrArg (fun k ↦ d.eigvec k.1)
        (Subtype.ext hij)))⟩
  obtain ⟨B, b, hBs, hb_coe⟩ := hs_ortho.exists_hilbertBasis_extension
  have : Countable B := countable_of_orthonormal_cont b.orthonormal
  have hX2_int := integrable_norm_sq_of_memLp_four_cont hs.memLp_Xstar_four
  have hae_orth : ∀ᵐ ω ∂P, ∀ β : B, (β : H₁) ∉ s → ⟪b β, M.Xstar ω⟫_ℝ = 0 := by
    rw [ae_all_iff]; intro β; by_cases hβs : (β : H₁) ∈ s
    · exact Eventually.of_forall fun _ h ↦ absurd hβs h
    · have hC0 : ⟪popCovX hs (b β), b β⟫_ℝ = 0 := by
        rw [← (d.hasSum_inner_self (b β)).tsum_eq]; convert tsum_zero with k
        by_cases hk : (k : ℕ∞) < d.rankPos
        · have h0 := b.orthonormal.2 (show (⟨d.eigvec k, hBs ⟨⟨k, hk⟩, rfl⟩⟩ : B) ≠ β from
            fun h ↦ hβs (h ▸ ⟨⟨k, hk⟩, rfl⟩))
          rw [hb_coe] at h0 ⊢; dsimp only at h0 ⊢; rw [h0]; ring
        · rw [d.eigval_eq_zero_of_ge hk, zero_mul]
      have hint0 : ∫ ω, ⟪b β, M.Xstar ω⟫_ℝ ^ 2 ∂P = 0 := by
        have h := popCovX_apply_inner hs (b β) (b β); rw [hC0] at h
        exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [real_inner_comm (b β), sq])).trans h.symm
      have hint_meas : Integrable (fun ω ↦ ⟪b β, M.Xstar ω⟫_ℝ ^ 2) P :=
        hX2_int.mono' ((continuous_inner.measurable.comp
          (measurable_const.prodMk M.measurable_Xstar)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ⟪b β, M.Xstar ω⟫_ℝ]
            have h := abs_real_inner_le_norm (b β) (M.Xstar ω)
            rw [b.orthonormal.1 β, one_mul] at h
            exact pow_le_pow_left₀ (abs_nonneg _) h 2)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_meas).mp hint0] with ω hω _ using sq_eq_zero_iff.mp hω
  have hsum_norm : ∀ᵐ ω ∂P, ∑' k : ℕ, ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2 = ‖M.Xstar ω‖ ^ 2 := by
    filter_upwards [hae_orth] with ω hω
    have hparse : ∑' i : B, ⟪b i, M.Xstar ω⟫_ℝ ^ 2 = ‖M.Xstar ω‖ ^ 2 := by
      simpa only [real_inner_comm (M.Xstar ω), ← sq, real_inner_self_eq_norm_sq] using
        b.tsum_inner_mul_inner (M.Xstar ω) (M.Xstar ω)
    let emb : Ipos → B := fun i ↦ ⟨d.eigvec i.1, hBs ⟨i, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      by_contra hne
      have h0 : ⟪d.eigvec i.1, d.eigvec j.1⟫_ℝ = 0 := d.eigvec_ortho (fun h ↦ hne (Subtype.ext h))
      have heq : d.eigvec i.1 = d.eigvec j.1 := congrArg Subtype.val hij
      rw [heq, real_inner_self_eq_norm_sq, d.eigvec_norm j.1 j.2] at h0; norm_num at h0
    have hsupp : Function.support (fun β : B ↦ ⟪b β, M.Xstar ω⟫_ℝ ^ 2) ⊆ Set.range emb :=
      fun β hβ ↦ by
        by_contra hnot
        exact hβ (by simp [hω β fun ⟨i, hi⟩ ↦ hnot ⟨i, Subtype.ext hi⟩])
    have hsum_eq : ∑' i : Ipos, ⟪d.eigvec i.1, M.Xstar ω⟫_ℝ ^ 2 =
        ∑' β : B, ⟪b β, M.Xstar ω⟫_ℝ ^ 2 := by
      rw [show (fun i : Ipos ↦ ⟪d.eigvec i.1, M.Xstar ω⟫_ℝ ^ 2) =
          fun i ↦ ⟪b (emb i), M.Xstar ω⟫_ℝ ^ 2 from funext fun i ↦ by rw [hb_coe],
        ← tsum_subtype_eq_of_support_subset hsupp,
        ← (Equiv.ofInjective emb hemb_inj).tsum_eq
          (fun β : Set.range emb ↦ ⟪b β.1, M.Xstar ω⟫_ℝ ^ 2)]; rfl
    have hsupp_nat : Function.support (fun k : ℕ ↦ ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2) ⊆
        {k : ℕ | (k : ℕ∞) < d.rankPos} := fun k hk ↦ by
      by_contra hge; exact hk (by simp [d.eigvec_zero_of_ge k hge])
    rw [← tsum_subtype_eq_of_support_subset hsupp_nat]; exact hsum_eq.trans hparse
  have hbound_K : ∀ K : ℕ, ∀ ω : Ω,
      ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K))
        (M.Xstar ω)‖ ^ 2 ≤ ‖M.Xstar ω‖ ^ 2 := fun K ω ↦ by
    rw [norm_sq_sub_finiteRankOrthoProj_eigvec_cont]
    linarith [Finset.sum_nonneg
      fun j (_ : j ∈ Finset.range K) ↦ sq_nonneg ⟪d.eigvec j, M.Xstar ω⟫_ℝ]
  have hdom : Tendsto (fun K ↦ ∫ ω, ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec
      (Finset.range K)) (M.Xstar ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    suffices h0 : Tendsto (fun K ↦ ∫ ω, ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec
        (Finset.range K)) (M.Xstar ω)‖ ^ 2 ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) by
      simpa only [integral_zero] using h0
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖M.Xstar ω‖ ^ 2) (fun K ↦
      (((ContinuousLinearMap.continuous _).measurable.comp M.measurable_Xstar).norm.pow_const
        2).aestronglyMeasurable) hX2_int (fun K ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound_K K ω) ?_
    filter_upwards [hsum_norm] with ω hω
    simp_rw [norm_sq_sub_finiteRankOrthoProj_eigvec_cont, ← hω]
    have hlim := (tendsto_const_nhds (x := ∑' k : ℕ, ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2)).sub
      (d.summable_inner_sq (M.Xstar ω)).tendsto_sum_tsum_nat
    rwa [sub_self] at hlim
  obtain ⟨K₀, hK₀⟩ := (hdom.eventually (gt_mem_nhds hη)).exists
  by_cases hK0_pos : 0 < d.eigval K₀
  · have hex : ∃ n : ℕ, K₀ < n ∧ d.eigval n < d.eigval K₀ := by
      obtain ⟨n, hn⟩ := (d.tendsto_eigval_zero.eventually (gt_mem_nhds hK0_pos)).exists
      by_cases hKn : K₀ < n
      · exact ⟨n, hKn, hn⟩
      · exact absurd (hn.trans_le (d.antitone_eigval (not_lt.mp hKn))) (lt_irrefl _)
    let K := Nat.find hex; have hK_spec := Nat.find_spec hex
    have hKm1 : d.eigval (K - 1) = d.eigval K₀ := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hK_spec.1) with hEq | hLt
      · rw [← hEq]
      · exact le_antisymm (d.antitone_eigval (Nat.le_sub_one_of_lt hK_spec.1)) (not_lt.mp fun h ↦
          Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one) ⟨hLt, h⟩)
    have hK0_int : Integrable (fun ω ↦ ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec
        (Finset.range K₀)) (M.Xstar ω)‖ ^ 2) P :=
      hX2_int.mono' (((ContinuousLinearMap.continuous _).measurable.comp
        M.measurable_Xstar).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound_K K₀ ω)
    refine ⟨K, d, by omega, hKm1 ▸ hK0_pos, hKm1 ▸ hK_spec.2, lt_of_le_of_lt
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hK0_int
        (Eventually.of_forall fun ω ↦ by
          dsimp only
          simp_rw [norm_sq_sub_finiteRankOrthoProj_eigvec_cont]
          linarith [Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun j ↦ ⟪d.eigvec j, M.Xstar ω⟫_ℝ ^ 2)
            (Finset.range_mono (le_of_lt hK_spec.1)) fun _ _ _ ↦ sq_nonneg _])) hK₀⟩
  · obtain ⟨K₁, _, hK1p, _⟩ := d.exists_spectralGap hpop0
    have hK0_rank : ¬ (K₀ : ℕ∞) < d.rankPos := fun h ↦ hK0_pos ((d.eigval_pos_iff K₀).mpr h)
    let r := d.rankPos.toNat
    have hr_eq : (r : ℕ∞) = d.rankPos :=
      ENat.natCast_toNat fun h ↦ hK0_rank (h ▸ WithTop.coe_lt_top K₀)
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hlt0 := (d.eigval_pos_iff 0).mp (hK1p.trans_le (d.antitone_eigval (Nat.zero_le _)))
      rw [← hr_eq, show (r : ℕ∞) = 0 from by simp [show r = 0 by omega]] at hlt0
      exact lt_irrefl 0 hlt0
    have hr_le : r ≤ K₀ := by
      by_contra hlt; exact hK0_rank (hr_eq ▸ Nat.cast_lt.mpr (not_le.mp hlt))
    have hproj_eq : ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range r) =
        ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K₀) := by
      rw [ContinuousLinearMap.finiteRankOrthoProj_def, ContinuousLinearMap.finiteRankOrthoProj_def]
      refine Finset.sum_subset (Finset.range_mono hr_le) fun j _ hjr ↦ ?_
      rw [d.eigvec_zero_of_ge j (hr_eq ▸ not_lt.mpr (Nat.cast_le.mpr
        (not_lt.mp (Finset.mem_range.not.mp hjr))))]; ext; simp
    refine ⟨r, d, hr_pos, (d.eigval_pos_iff (r - 1)).mpr (hr_eq ▸ Nat.cast_lt.mpr (by omega)), ?_,
      hproj_eq ▸ hK₀⟩
    rw [d.eigval_eq_zero_of_ge (by rw [← hr_eq]; exact lt_irrefl _)]
    exact (d.eigval_pos_iff (r - 1)).mpr (hr_eq ▸ Nat.cast_lt.mpr (by omega))

private lemma measureReal_le_integral_sq_div_cont {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) Q)
    {a : ℝ} (ha : 0 < a) : Q.real {ω | a ≤ f ω} ≤ (∫ ω, f ω ^ 2 ∂Q) / a ^ 2 :=
  (measureReal_mono fun _ hω ↦ pow_le_pow_left₀ ha.le hω 2).trans ((le_div_iff₀' (sq_pos_of_pos
    ha)).mpr (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hf _))

private lemma hsCarrier_norm_sq_eq_cont {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    ‖S‖ ^ 2 = S.toContinuousLinearMap.hilbertSchmidtInner S.toContinuousLinearMap := by
  simp [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

private lemma norm_toContinuousLinearMap_le_hsCarrier_cont {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    ‖S.toContinuousLinearMap‖ ≤ ‖S‖ := by
  let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
  simpa [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt] using
    ContinuousLinearMap.norm_le_hilbertSchmidtNorm S.toContinuousLinearMap b₀
      ((TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b₀).mp
        S.mem_finiteSubmodule)

private lemma isHilbertSchmidt_hsCarrier_cont {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    S.toContinuousLinearMap.IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b]
  exact S.mem_finiteSubmodule

private lemma hilbertSchmidtInner_sum_left_cont {α E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset α) (f : α → E →L[ℝ] F) (hf : ∀ a ∈ s, (f a).IsHilbertSchmidt)
    {T : E →L[ℝ] F} (hT : T.IsHilbertSchmidt) :
    (∑ a ∈ s, f a).hilbertSchmidtInner T = ∑ a ∈ s, (f a).hilbertSchmidtInner T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ContinuousLinearMap.hilbertSchmidtInner_add_left (hf a (Finset.mem_insert_self a s))
        (ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun x hx ↦
          hf x (Finset.mem_insert_of_mem hx)) hT,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma hilbertSchmidtInner_sum_right_cont {α E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : E →L[ℝ] F} (hS : S.IsHilbertSchmidt) (s : Finset α) (f : α → E →L[ℝ] F)
    (hf : ∀ a ∈ s, (f a).IsHilbertSchmidt) :
    S.hilbertSchmidtInner (∑ a ∈ s, f a) = ∑ a ∈ s, S.hilbertSchmidtInner (f a) := by
  rw [← ContinuousLinearMap.hilbertSchmidtInner_conj_symm,
    hilbertSchmidtInner_sum_left_cont s f hf hS, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ ContinuousLinearMap.hilbertSchmidtInner_conj_symm _ _

private lemma hilbertSchmidtInner_rankOne_cont {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v₁ v₂ : F) (u₁ u₂ : E) :
    (InnerProductSpace.rankOne ℝ v₁ u₁).hilbertSchmidtInner
        (InnerProductSpace.rankOne ℝ v₂ u₂) = ⟪v₁, v₂⟫_ℝ * ⟪u₁, u₂⟫_ℝ := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_def]
  set b₀ := (exists_hilbertBasis ℝ E).choose_spec.choose
  simp_rw [show ∀ i, ⟪InnerProductSpace.rankOne ℝ v₁ u₁ (b₀ i),
      InnerProductSpace.rankOne ℝ v₂ u₂ (b₀ i)⟫_ℝ = (⟪u₁, b₀ i⟫_ℝ * ⟪b₀ i, u₂⟫_ℝ) * ⟪v₁, v₂⟫_ℝ
    from fun i ↦ by
      simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]; rw [real_inner_comm u₂ (b₀ i)]; ring,
    tsum_mul_right, b₀.tsum_inner_mul_inner u₁ u₂, mul_comm]

private lemma hilbertSchmidtInner_rankOne_left_cont {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) {T : E →L[ℝ] E}
    (hT : T.IsHilbertSchmidt) :
    (InnerProductSpace.rankOne ℝ x x).hilbertSchmidtInner T = ⟪T x, x⟫_ℝ := by
  let b₀ := (exists_hilbertBasis ℝ E).choose_spec.choose
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum (isHilbertSchmidt_rankOne x x) hT b₀]
  have hterm : ∀ i, ⟪InnerProductSpace.rankOne ℝ x x (b₀ i), T (b₀ i)⟫_ℝ =
      ⟪x, b₀ i⟫_ℝ * ⟪b₀ i, T.adjoint x⟫_ℝ := fun i ↦ by
    rw [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real,
      ← ContinuousLinearMap.adjoint_inner_left, real_inner_comm (T.adjoint x) (b₀ i)]
  simp_rw [hterm, b₀.tsum_inner_mul_inner x (T.adjoint x), ContinuousLinearMap.adjoint_inner_right]

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma hsNorm_sq_hatCovXHS_sub_carrier_cont (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω)
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H₁ H₁).Carrier) :
    ‖hatCovXHS X n ω - S‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪X (k : ℤ) ω, X (l : ℤ) ω⟫_ℝ ^ 2 -
        2 * (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ⟪S.toContinuousLinearMap (X (k : ℤ) ω), X (k : ℤ) ω⟫_ℝ + ‖S‖ ^ 2 := by
  let A : H₁ →L[ℝ] H₁ := hatCovX X n ω
  let T : H₁ →L[ℝ] H₁ := S.toContinuousLinearMap
  have hsub : ∀ k ∈ Finset.range n,
      (InnerProductSpace.rankOne ℝ (X (k : ℤ) ω) (X (k : ℤ) ω)).IsHilbertSchmidt :=
    fun k _ ↦ isHilbertSchmidt_rankOne _ _
  have hA_hs : A.IsHilbertSchmidt := isHilbertSchmidt_hatCovX X n ω
  have hT_hs : T.IsHilbertSchmidt := isHilbertSchmidt_hsCarrier_cont S
  have hAA : A.hilbertSchmidtInner A = (n : ℝ)⁻¹ ^ 2 *
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ⟪X (k : ℤ) ω, X (l : ℤ) ω⟫_ℝ ^ 2 := by
    simp only [A, hatCovX_def, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
      ContinuousLinearMap.hilbertSchmidtInner_smul_right, starRingEnd_apply, star_trivial,
      hilbertSchmidtInner_sum_left_cont _ _ hsub
        (ContinuousLinearMap.IsHilbertSchmidt.finset_sum hsub)]
    rw [Finset.sum_congr rfl fun k hk ↦
      hilbertSchmidtInner_sum_right_cont (hsub k hk) (Finset.range n) _ hsub]
    simp_rw [hilbertSchmidtInner_rankOne_cont, ← sq]; ring
  have hAT : A.hilbertSchmidtInner T =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪T (X (k : ℤ) ω), X (k : ℤ) ω⟫_ℝ := by
    simp only [A, hatCovX_def, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
      starRingEnd_apply, star_trivial, hilbertSchmidtInner_sum_left_cont _ _ hsub hT_hs]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hilbertSchmidtInner_rankOne_left_cont _ hT_hs
  rw [hsCarrier_norm_sq_eq_cont, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    toContinuousLinearMap_hatCovXHS]
  change (A - T).hilbertSchmidtInner (A - T) = _
  rw [ContinuousLinearMap.hilbertSchmidtInner_sub_left hA_hs hT_hs (hA_hs.sub hT_hs),
    ContinuousLinearMap.hilbertSchmidtInner_sub_right hA_hs hA_hs hT_hs,
    ContinuousLinearMap.hilbertSchmidtInner_sub_right hT_hs hA_hs hT_hs,
    ← ContinuousLinearMap.hilbertSchmidtInner_conj_symm T A, starRingEnd_apply, star_trivial,
    hAA, hAT, hsCarrier_norm_sq_eq_cont S]
  change _ = _ + T.hilbertSchmidtInner T; ring

private lemma measurable_sq_hatCovXHS_sub_popCovXHS_cont (hs : HilbertSetting P μ M) (n : ℕ) :
    Measurable (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2) := by
  simp_rw [hsNorm_sq_hatCovXHS_sub_carrier_cont]
  let T := (popCovXHS hs).toContinuousLinearMap
  exact ((((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
    Finset.measurable_fun_sum (Finset.range n) fun l _ ↦
      (continuous_inner.measurable.comp
        ((M.measurable_X k).prodMk (M.measurable_X l))).pow_const 2).const_mul _).sub
    ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
      continuous_inner.measurable.comp ((T.continuous.measurable.comp
        (M.measurable_X k)).prodMk (M.measurable_X k))).const_mul _)).add_const _)

private lemma integrable_sq_hatCovXHS_sub_popCovXHS_cont (hs : HilbertSetting P μ M) (n : ℕ) :
    Integrable (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2) P := by
  let T := (popCovXHS hs).toContinuousLinearMap
  have hint_kl : ∀ k l : ℕ, Integrable (fun ω ↦ ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2) P :=
    fun k l ↦ ((integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_X_four k)).add
      (integrable_norm_pow_four_of_memLp_four_cont (hs.memLp_X_four l))).mono'
      ((continuous_inner.measurable.comp
        ((M.measurable_X k).prodMk (M.measurable_X l))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2 ≤
            ‖M.X (k : ℤ) ω‖ ^ 2 * ‖M.X (l : ℤ) ω‖ ^ 2 := by
          rw [← sq_abs ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
            (mul_pow _ _ _)
        nlinarith [sq_nonneg (‖M.X (k : ℤ) ω‖ ^ 2 - ‖M.X (l : ℤ) ω‖ ^ 2)])
  have hint_k : ∀ k : ℕ, Integrable (fun ω ↦ ⟪T (M.X (k : ℤ) ω), M.X (k : ℤ) ω⟫_ℝ) P :=
    fun k ↦ ((integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k)).const_mul ‖T‖).mono'
      (continuous_inner.measurable.comp ((T.continuous.measurable.comp (M.measurable_X k)).prodMk
        (M.measurable_X k))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (T.le_opNorm _) (norm_nonneg _))).trans_eq (by ring))
  have hint_rhs : Integrable (fun ω ↦
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2 -
        2 * (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪T (M.X (k : ℤ) ω), M.X (k : ℤ) ω⟫_ℝ +
        ‖popCovXHS hs‖ ^ 2) P :=
    (((MeasureTheory.integrable_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun l _ ↦ hint_kl k l).const_mul _).sub
      ((MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_k k).const_mul _)).add
      (integrable_const _)
  exact hint_rhs.congr (Eventually.of_forall fun ω ↦
    (hsNorm_sq_hatCovXHS_sub_carrier_cont M.X n ω (popCovXHS hs)).symm)

private lemma toContinuousLinearMap_popCovXHS (hs : HilbertSetting P μ M) :
    (popCovXHS hs).toContinuousLinearMap = popCovX hs := by
  let T : H₁ →L[ℝ] H₁ := (popCovXHS hs).toContinuousLinearMap
  obtain ⟨C_X, hC_X⟩ := integral_sq_hilbertSchmidtNorm_hatCovXHS_sub_popCovXHS_le hs
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  have hle : ∀ n : ℕ, 1 ≤ n →
      |⟪T x, y⟫_ℝ - ⟪popCovX hs x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ * Real.sqrt (max C_X 0 / n) := by
    intro n hn
    have hcov_int := integrable_sq_hatCovXHS_sub_popCovXHS_cont hs n
    have hnorm_meas : Measurable (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖) := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using
        (measurable_sq_hatCovXHS_sub_popCovXHS_cont hs n).sqrt
    have hnorm_mem : MemLp (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖) 2 P :=
      memLp_two_iff_integrable_sq hnorm_meas.aestronglyMeasurable |>.mpr hcov_int
    have hterm_int : ∀ k : ℕ, Integrable (fun ω ↦ ⟪M.X (k : ℤ) ω, x⟫_ℝ *
        ⟪M.X (k : ℤ) ω, y⟫_ℝ) P := fun k ↦
      ((integrable_norm_sq_of_memLp_four_cont (hs.memLp_X_four k)).const_mul
        (‖x‖ * ‖y‖)).mono' ((continuous_inner.measurable.comp
          ((M.measurable_X k).prodMk measurable_const)).mul (continuous_inner.measurable.comp
          ((M.measurable_X k).prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have hmean_hat : ∫ ω, ⟪hatCovX M.X n ω x, y⟫_ℝ ∂P = ⟪popCovX hs x, y⟫_ℝ := by
      have hterm_eq : ∀ k : ℕ,
          ∫ ω, ⟪M.X (k : ℤ) ω, x⟫_ℝ * ⟪M.X (k : ℤ) ω, y⟫_ℝ ∂P = ⟪popCovX hs x, y⟫_ℝ := fun k ↦ by
        rw [popCovX_apply_inner hs x y]
        let g : H₁ → ℝ := fun z ↦ ⟪z, x⟫_ℝ * ⟪z, y⟫_ℝ
        have hg : Measurable g :=
          (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)).mul
            (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const))
        simpa only [Function.comp_apply] using ((M.stationary_X (k : ℤ)).comp hg).integral_eq
      simp_rw [hatCovX_apply, inner_smul_left, RCLike.conj_to_real, sum_inner, inner_smul_left,
        RCLike.conj_to_real]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hterm_int k]
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    have hint_sub : ∫ ω, ⟪(T - hatCovX M.X n ω) x, y⟫_ℝ ∂P = ⟪T x, y⟫_ℝ - ⟪popCovX hs x, y⟫_ℝ := by
      have hhat_int : Integrable (fun ω ↦ ⟪hatCovX M.X n ω x, y⟫_ℝ) P :=
        ((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦
          hterm_int k).const_mul (n : ℝ)⁻¹).congr (Eventually.of_forall fun ω ↦ by
            simp [hatCovX_apply, inner_smul_left, sum_inner, Finset.mul_sum])
      simp_rw [sub_apply, inner_sub_left]
      rw [integral_sub (integrable_const _) hhat_int, integral_const, smul_eq_mul, probReal_univ,
        one_mul, hmean_hat]
    rw [← hint_sub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hnorm_mem.integrable one_le_two).const_mul (‖x‖ * ‖y‖))
      (Eventually.of_forall fun ω ↦ ?_)).trans ?_
    · dsimp only; rw [Real.norm_eq_abs]
      have h1 : |⟪(T - hatCovX M.X n ω) x, y⟫_ℝ| ≤ ‖T - hatCovX M.X n ω‖ * ‖x‖ * ‖y‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((T - hatCovX M.X n ω).le_opNorm x) (norm_nonneg y))
      have h2 : ‖T - hatCovX M.X n ω‖ ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
        rw [norm_sub_rev]
        simpa [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
          toContinuousLinearMap_hatCovXHS] using
          norm_toContinuousLinearMap_le_hsCarrier_cont (hatCovXHS M.X n ω - popCovXHS hs)
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg x)) (norm_nonneg y)).trans_eq (by ring))
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((integral_norm_le_sqrt_integral_sq hnorm_mem).trans
        (Real.sqrt_le_sqrt ?_)) (by positivity)
      exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr ((hC_X n hn).trans (le_max_left C_X 0))
  have hlim : Tendsto (fun n : ℕ ↦ ‖x‖ * ‖y‖ * Real.sqrt (max C_X 0 / n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ max C_X 0 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.sqrt_zero] using tendsto_const_nhds.mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
  have hle0 : |⟪T x, y⟫_ℝ - ⟪popCovX hs x, y⟫_ℝ| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.comp (tendsto_add_atTop_nat 1))
      fun n ↦ hle (n + 1) (by omega)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private lemma prob_continuous_hatRho_err_le (hs : HilbertSetting P μ M) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (herr : ContinuousErrorHolder M α) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (α / 2)) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Ω → H₁, Measurable Z → IdentDistrib Z M.Xstar P P →
      P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} < δ := by
  have hX2_int := integrable_norm_sq_of_memLp_four_cont hs.memLp_Xstar_four
  have hid_pre : ∀ {Z : Ω → H₁}, Measurable Z → IdentDistrib Z M.Xstar P P →
      ∀ {s : Set H₁}, MeasurableSet s → P (Z ⁻¹' s) = P (M.Xstar ⁻¹' s) :=
    fun {_} hZ hZd {_} hs_m ↦ by
      rw [← Measure.map_apply hZ hs_m, hZd.map_eq, Measure.map_apply M.measurable_Xstar hs_m]
  by_cases hpop0 : popCovX hs = 0
  · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H₁
    have hae_D : ∀ᵐ ω ∂P, ∀ x ∈ D, ⟪x, M.Xstar ω⟫_ℝ = 0 := (ae_ball_iff hDc).mpr fun x _ ↦ by
      have hint0 : ∫ ω, ⟪x, M.Xstar ω⟫_ℝ ^ 2 ∂P = 0 := by
        have h := popCovX_apply_inner hs x x; rw [hpop0, zero_apply, inner_zero_left] at h
        exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [real_inner_comm x, sq])).trans h.symm
      have hint_meas : Integrable (fun ω ↦ ⟪x, M.Xstar ω⟫_ℝ ^ 2) P :=
        (hX2_int.const_mul (‖x‖ ^ 2)).mono' ((continuous_inner.measurable.comp
          (measurable_const.prodMk M.measurable_Xstar)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ⟪x, M.Xstar ω⟫_ℝ]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (M.Xstar ω))
              2).trans_eq (mul_pow _ _ _))
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_meas).mp hint0] with ω hω using sq_eq_zero_iff.mp hω
    have hXae : M.Xstar =ᵐ[P] 0 := by
      filter_upwards [hae_D] with ω hω
      have hclosed : IsClosed {x : H₁ | ⟪x, M.Xstar ω⟫_ℝ = 0} :=
        isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
      have huniv := hDd.closure_eq ▸ hclosed.closure_subset_iff.mpr hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        simpa [real_inner_self_eq_norm_sq] using huniv (Set.mem_univ (M.Xstar ω))))
    refine ⟨0, fun n _ Z hZ hZd ↦ ?_⟩
    have hm0 : P {ω | Z ω ≠ 0} = 0 :=
      (hid_pre hZ hZd (MeasurableSet.singleton 0).compl).trans (ae_iff.mp hXae)
    have hsub : {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} ⊆ {ω | Z ω ≠ 0} := fun ω hω h0 ↦
      by simp only [Set.mem_ofPred_eq, h0, map_zero, hs.hρ, sub_self, norm_zero] at hω; linarith
    have hreal0 : P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq (by simp [measureReal_def, hm0]))
        measureReal_nonneg
    linarith
  · let c : ℝ := max 1 ‖hs.ρOp‖
    have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc_op : ‖hs.ρOp‖ ≤ c := le_max_right _ _
    obtain ⟨R, hR0, hR_tail⟩ : ∃ R : ℝ, 0 < R ∧ (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) / R ^ 2 < δ / 5 := by
      let M2 := ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P
      have hM2 : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
      refine ⟨Real.sqrt (10 * (M2 + 1) / δ), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
      exact (show M2 < 2 * (M2 + 1) by linarith).trans_eq (by field_simp; ring)
    let η : ℝ := δ * ε ^ 2 / (50 * c ^ 2)
    obtain ⟨K, d, hK1, hlam_pos, hgap_lt, htail_lt⟩ := exists_spectral_tail_with_gap_cont hs hpop0
      (by positivity : 0 < η)
    let lamK := d.eigval (K - 1); let gap := d.eigval (K - 1) - d.eigval K
    have hgap : 0 < gap := sub_pos.mpr hgap_lt
    let PiK := ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K)
    let δ_gap := min (lamK / 2) (gap / 2)
    have hδ_gap : 0 < δ_gap := lt_min (half_pos hlam_pos) (half_pos hgap)
    obtain ⟨C_X, hC_X⟩ := integral_sq_hilbertSchmidtNorm_hatCovXHS_sub_popCovXHS_le hs
    obtain ⟨C_sup, hC_sup⟩ := integral_sup_norm_empEpsX_le hs hα_pos hα_le herr
    let C_sup' := max C_sup 0
    let α1 := c * (2 * Real.sqrt K / gap) * R
    have hcov_tend : Tendsto (fun n : ℕ ↦ C_X / ((n : ℝ) * δ_gap ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ_gap))
    have hdk_tend : Tendsto (fun n : ℕ ↦ 9 * α1 ^ 2 * C_X / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε))
    have hnoise_tend : Tendsto (fun n : ℕ ↦
        3 * R * C_sup' * (m n / (n : ℝ) ^ (α / 2)) / ε) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hm_rate).div_const ε
    have hminv_ev : ∀ᶠ n : ℕ in atTop, (m n)⁻¹ ≤ lamK / 2 :=
      (hm_inf.eventually_ge_atTop (2 / lamK)).mono fun n hn ↦ by
        refine (inv_le_iff_one_le_mul₀ ((by positivity : 0 < 2 / lamK).trans_le hn)).mpr ?_
        have h1 := mul_le_mul_of_nonneg_right hn (half_pos hlam_pos).le
        have hlam_ne : lamK ≠ 0 := hlam_pos.ne'
        have h2 : (2 / lamK) * (lamK / 2) = 1 := by field_simp
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and ((hm_inf.eventually_gt_atTop
      0).and (hminv_ev.and ((hcov_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))).and
        ((hdk_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))).and
          (hnoise_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))))))))
    refine ⟨N, fun n hn Z hZ hZd ↦ ?_⟩
    obtain ⟨hn1, hmpos, hminv, hp1, hp2, hp3⟩ := hN n hn
    let E1 : Set Ω := {ω | δ_gap ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖}
    let E2 : Set Ω := {ω | R ≤ ‖Z ω‖}
    let E3 : Set Ω := {ω | ε / 3 ≤ c * ‖(1 - PiK) (Z ω)‖}
    let E4 : Set Ω := {ω | ε / 3 ≤ α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖}
    let E5 : Set Ω := {ω | ε / 3 ≤ m n * R * (⨆ t : unitInterval, ‖empEpsX M n ω t‖)}
    have hdiv_iff : ∀ a b : ℝ, 0 < a → (ε / 3 ≤ a * b ↔ ε / (3 * a) ≤ b) := fun a b ha ↦ by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3), div_le_iff₀ (by positivity : (0 : ℝ) < 3 * a)]
      constructor <;> intro h <;> linarith
    have hsub_ev : {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} ⊆
        E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
      intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
      have h1lt : ‖hatCovXHS M.X n ω - popCovXHS hs‖ < δ_gap := not_le.mp h1
      have h2lt : ‖Z ω‖ < R := not_le.mp h2
      have h3lt : c * ‖(1 - PiK) (Z ω)‖ < ε / 3 := not_le.mp h3
      have h4lt : α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖ < ε / 3 := not_le.mp h4
      have h5lt : m n * R * (⨆ t : unitInterval, ‖empEpsX M n ω t‖) < ε / 3 := not_le.mp h5
      have hcov_op : ‖hatCovX M.X n ω - popCovX hs‖ ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
        simpa [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
          toContinuousLinearMap_hatCovXHS, toContinuousLinearMap_popCovXHS hs] using
          norm_toContinuousLinearMap_le_hsCarrier_cont (hatCovXHS M.X n ω - popCovXHS hs)
      have hK_le_Tn : K ≤ truncationParam M.X m n ω := by
        refine le_truncationParam_of_le_posEigval M.X m n ω hK1 hmpos ?_
        rw [← hatSpecDecomp_eigval_eq_posEigval]
        linarith [abs_sub_lt_iff.mp ((ContinuousLinearMap.abs_eigval_sub_le_norm
          (hatSpecDecomp M.X n ω) d (K - 1)).trans_lt ((hcov_op.trans_lt h1lt).trans_le
            (min_le_left _ _)))]
      have hgap_hat : gap / 2 < d.eigval (K - 1) - (hatSpecDecomp M.X n ω).eigval K := by
        linarith [abs_sub_lt_iff.mp ((ContinuousLinearMap.abs_eigval_sub_le_norm
          (hatSpecDecomp M.X n ω) d K).trans_lt ((hcov_op.trans_lt h1lt).trans_le
            (min_le_right _ _)))]
      have hproj_norm : ‖(1 - hatProj M.X n K ω) ∘L PiK‖ ≤
          (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
        have hdk := ContinuousLinearMap.positive_eigenproj_davisKahan_le (hatSpecDecomp M.X n ω) d
          (J := Finset.range K) subset_rfl (sub_pos.mp (lt_trans (half_pos hgap) hgap_hat))
        have hdiv : Real.sqrt K * ‖popCovX hs - hatCovX M.X n ω‖ /
            (d.eigval (K - 1) - (hatSpecDecomp M.X n ω).eigval K) ≤
            (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
          rw [norm_sub_rev]
          exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcov_op
            (Real.sqrt_nonneg _)) (half_pos hgap) hgap_hat.le).trans_eq (by ring)
        simpa [hatProj_def, PiK] using hdk.trans hdiv
      have ht1 : ‖hs.ρOp ((1 - hatProj M.X n (truncationParam M.X m n ω) ω) (Z ω))‖ ≤
          α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖ + c * ‖(1 - PiK) (Z ω)‖ := by
        have hnorm_p : ‖(1 - hatProj M.X n (truncationParam M.X m n ω) ω) (Z ω)‖ ≤
            (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ * R +
              ‖(1 - PiK) (Z ω)‖ := by
          have hlin : (1 - hatProj M.X n K ω) (Z ω) = ((1 - hatProj M.X n K ω) ∘L PiK) (Z ω) +
              (1 - hatProj M.X n K ω) ((1 - PiK) (Z ω)) := by
            conv_lhs => rw [show Z ω = PiK (Z ω) + (1 - PiK) (Z ω) by simp [sub_apply], map_add]
            rw [← ContinuousLinearMap.comp_apply]
          exact (norm_one_sub_hatProj_le_of_le M.X n ω hK_le_Tn (Z ω)).trans (by
            rw [hlin]; exact (norm_add_le _ _).trans (add_le_add
              ((((1 - hatProj M.X n K ω) ∘L PiK).le_opNorm (Z ω)).trans
                (mul_le_mul hproj_norm h2lt.le (norm_nonneg _) (by positivity)))
              (((1 - hatProj M.X n K ω).le_opNorm _).trans
                (mul_le_of_le_one_left (norm_nonneg _) (norm_sub_hatProj_le_one M.X n K ω)))))
        exact ((hs.ρOp.le_opNorm _).trans (mul_le_mul hc_op hnorm_p (norm_nonneg _) hc.le)).trans_eq
          (by dsimp [α1]; ring)
      have ht2 : ‖hatCovEpsX M.ε M.X n ω (hatCovXInvTrunc M.X m n ω (Z ω))‖ ≤
          m n * R * (⨆ t : unitInterval, ‖empEpsX M n ω t‖) := by
        have hE_norm := norm_hatCovEpsX_le_sup_empEpsX M n ω
        have hinv_norm : ‖hatCovXInvTrunc M.X m n ω (Z ω)‖ ≤ m n * R :=
          ((hatCovXInvTrunc M.X m n ω).le_opNorm (Z ω)).trans
            (mul_le_mul (norm_hatCovXInvTrunc_le M.X m n ω hmpos) h2lt.le (norm_nonneg _) hmpos.le)
        have hsup_nn : 0 ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖ :=
          (norm_nonneg _).trans hE_norm
        exact (((hatCovEpsX M.ε M.X n ω).le_opNorm _).trans
          (mul_le_mul hE_norm hinv_norm (norm_nonneg _) hsup_nn)).trans_eq (by ring)
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [show hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω) = -(hs.ρOp - hatRho M.X M.Y m n ω) (Z ω)
          by simp [hs.hρ, sub_apply], norm_neg, sub_hatRho_eq M hs.hρ m n ω, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hω
      have := (norm_sub_le _ _).trans (add_le_add ht1 ht2); linarith
    have hcov_int := integrable_sq_hatCovXHS_sub_popCovXHS_cont hs n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hE1 : P.real E1 < δ / 5 := (measureReal_le_integral_sq_div_cont hcov_int hδ_gap).trans_lt
      (((div_le_div_of_nonneg_right ((le_div_iff₀' hn_pos).mpr (hC_X n hn1))
        (by positivity)).trans_eq (div_div _ _ _)).trans_lt hp1)
    have hE2 : P.real E2 < δ / 5 := by
      have hid : P.real E2 = P.real {ω | R ≤ ‖M.Xstar ω‖} := congrArg ENNReal.toReal
        (hid_pre hZ hZd (measurable_norm measurableSet_Ici))
      rw [hid]; exact (measureReal_le_integral_sq_div_cont hX2_int hR0).trans_lt hR_tail
    have hE3 : P.real E3 < δ / 5 := by
      have hid : P.real E3 = P.real {ω | ε / (3 * c) ≤ ‖(1 - PiK) (M.Xstar ω)‖} := by
        rw [show {ω | ε / (3 * c) ≤ ‖(1 - PiK) (M.Xstar ω)‖} =
          {ω | ε / 3 ≤ c * ‖(1 - PiK) (M.Xstar ω)‖} from Set.ext fun ω ↦ (hdiv_iff c _ hc).symm]
        exact congrArg ENNReal.toReal (hid_pre hZ hZd
          (((ContinuousLinearMap.continuous _).measurable.norm.const_mul c) measurableSet_Ici))
      have htail_int : Integrable (fun ω ↦ ‖(1 - PiK) (M.Xstar ω)‖ ^ 2) P :=
        hX2_int.mono' (((ContinuousLinearMap.continuous _).measurable.comp
          M.measurable_Xstar).norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
              norm_sq_sub_finiteRankOrthoProj_eigvec_cont]
            linarith [Finset.sum_nonneg
              fun j (_ : j ∈ Finset.range K) ↦ sq_nonneg ⟪d.eigvec j, M.Xstar ω⟫_ℝ])
      rw [hid]; exact (measureReal_le_integral_sq_div_cont htail_int (by positivity)).trans_lt
        ((div_lt_iff₀ (by positivity)).mpr (htail_lt.trans (by
          rw [show (δ / 5) * (ε / (3 * c)) ^ 2 = (50 / 45) * η by dsimp [η]; ring]
          linarith [show 0 < η from by positivity])))
    have hE4 : P.real E4 < δ / 5 := by
      by_cases hα0 : α1 = 0
      · rw [show E4 = ∅ from by ext ω; simp [E4, hα0]; linarith]; simp; linarith
      · rw [show E4 = {ω | ε / (3 * α1) ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖} from
          Set.ext fun ω ↦ hdiv_iff α1 _ (lt_of_le_of_ne (by positivity) (Ne.symm hα0))]
        exact (measureReal_le_integral_sq_div_cont hcov_int (by positivity)).trans_lt
          (((div_le_div_of_nonneg_right ((le_div_iff₀' hn_pos).mpr (hC_X n hn1))
            (by positivity)).trans_eq (by field_simp; ring)).trans_lt hp2)
    have hE5 : P.real E5 < δ / 5 := by
      rw [show E5 = {ω | ε / (3 * (m n * R)) ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖} from
        Set.ext fun ω ↦ hdiv_iff (m n * R) _ (by positivity)]
      have hsup_nn : ∀ ω, 0 ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖ := fun ω ↦
        (norm_nonneg _).trans (norm_hatCovEpsX_le_sup_empEpsX M n ω)
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hsup_nn)
        (integrable_sup_norm_empEpsX hs n) (ε / (3 * (m n * R)))
      have hle_div : P.real {ω | ε / (3 * (m n * R)) ≤ ⨆ t : unitInterval, ‖empEpsX M n ω t‖} ≤
          (∫ ω, (⨆ t : unitInterval, ‖empEpsX M n ω t‖) ∂P) / (ε / (3 * (m n * R))) :=
        (le_div_iff₀' (by positivity : 0 < ε / (3 * (m n * R)))).mpr hmk
      have hint_bd : ∫ ω, (⨆ t : unitInterval, ‖empEpsX M n ω t‖) ∂P ≤
          C_sup' * (n : ℝ) ^ (-(α / 2)) :=
        (hC_sup n hn1).trans (mul_le_mul_of_nonneg_right (le_max_left C_sup 0) (by positivity))
      have hrpow_eq : m n * (n : ℝ) ^ (-(α / 2)) = m n / (n : ℝ) ^ (α / 2) := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
      refine (hle_div.trans ?_).trans_lt hp3
      calc (∫ ω, (⨆ t : unitInterval, ‖empEpsX M n ω t‖) ∂P) / (ε / (3 * (m n * R)))
          ≤ (C_sup' * (n : ℝ) ^ (-(α / 2))) / (ε / (3 * (m n * R))) :=
            div_le_div_of_nonneg_right hint_bd (by positivity)
        _ = 3 * R * C_sup' * (m n / (n : ℝ) ^ (α / 2)) / ε := by
            rw [div_div_eq_mul_div, ← hrpow_eq]; ring
    linarith [measureReal_mono (μ := P) hsub_ev,
      measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3 ∪ E4) E5,
      measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3) E4,
      measureReal_union_le (μ := P) (E1 ∪ E2) E3, measureReal_union_le (μ := P) E1 E2]

/-- Out-of-sample prediction consistency (`a:consistOut`) for `hatRho` when
`H₂ = C(unitInterval, ℝ)`, `ContinuousErrorHolder M α` holds with `0 < α ≤ 1`, and `m_n → ∞`
with `m_n = o(n^{\alpha/2})`. -/
theorem outOfSampleConsistent_hatRho_continuous (hs : HilbertSetting P μ M) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (herr : ContinuousErrorHolder M α) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (α / 2)) atTop (𝓝 0)) :
    OutOfSampleConsistent P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.Xstar := by
  rw [outOfSampleConsistent_iff]; intro ε hε
  have hreal : Tendsto
      (fun n ↦ P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖})
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := prob_continuous_hatRho_err_le hs hα_pos hα_le herr hm_inf hm_rate hε hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hN n hn M.Xstar M.measurable_Xstar (IdentDistrib.refl M.measurable_Xstar.aemeasurable)
  refine (ENNReal.tendsto_ofReal hreal).congr' (Eventually.of_forall fun n ↦ ?_) |> fun h ↦ by
    simpa only [ENNReal.ofReal_zero] using h
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- In-sample prediction consistency (`a:consistIn`) for `hatRho` when `H₂ = C(unitInterval, ℝ)`,
`ContinuousErrorHolder M α` holds with `0 < α ≤ 1`, and `m_n → ∞` with `m_n = o(n^{\alpha/2})`. -/
theorem inSampleConsistent_hatRho_continuous (hs : HilbertSetting P μ M) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (herr : ContinuousErrorHolder M α) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (α / 2)) atTop (𝓝 0)) :
    InSampleConsistent P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X := by
  have hm : ∀ n k : ℕ, Measurable (fun ω ↦
      ‖hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω)‖) := fun n k ↦
    ((measurable_hatRho_eval M m n (M.measurable_X k)).sub
      (M.measurable_ρ.comp (M.measurable_X k))).norm
  rw [inSampleConsistent_iff_avg hm]; intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := prob_continuous_hatRho_err_le hs hα_pos hα_le herr hm_inf hm_rate hε hδ
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hsum : ∑ k ∈ Finset.range n,
      P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω)‖} <
      (n : ℝ) * δ := by
    simpa [nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn1⟩
      (fun k _ ↦ hN n (le_trans (le_max_right _ _) hn) (M.X (k : ℤ)) (M.measurable_X k)
        (M.stationary_X k))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))]
  exact (mul_lt_mul_of_pos_left hsum (inv_pos.mpr hn_pos)).trans_eq (by field_simp)

/-- **Proposition `p:mainc1` (`L491–497`, `L1153–1240`):**
when `H₂ = C(unitInterval, ℝ)`, Assumption `a:hilbertsetting` and
Assumption `a:continuoussetting`(a) hold (`0 < α ≤ 1`), and `m_n → ∞` satisfies
`m_n = o(n^{\alpha/2})`, the single-truncated FPCA estimator `hatRho` satisfies
Assumption `a:consist` (`PredictionConsistency`). -/
theorem predictionConsistency_hatRho_continuous (hs : HilbertSetting P μ M) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (herr : ContinuousErrorHolder M α) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (α / 2)) atTop (𝓝 0)) :
    PredictionConsistency P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X M.Xstar :=
  (predictionConsistency_iff ..).mpr
    ⟨outOfSampleConsistent_hatRho_continuous hs hα_pos hα_le herr hm_inf hm_rate,
      inSampleConsistent_hatRho_continuous hs hα_pos hα_le herr hm_inf hm_rate⟩

end MainPropositionC1

end

end Papers.arxiv_2105_01412
