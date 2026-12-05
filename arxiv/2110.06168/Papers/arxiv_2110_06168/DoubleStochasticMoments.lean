module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_06168.DoubleStochasticAR
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Process.DownwardCondExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Moments and Optimal Conditional Forecasts for DS-AR($p$)

Formalizes the second half of Section 7.4 ("Double Stochastic AR Models") of arXiv:2110.06168v1
(lines 1235–1290): repaired Proposition 9 (`PROPABSSUM1`) unconditional moments and variance,
repaired Proposition 10 (`PROBOPTPRED`) optimal conditional predictor, forecast error, conditional
variance, finite-observation specialization, and remote-past limits (under a $\mu$-trivial
remote-past tail $\sigma$-algebra, proving $L^2(\mu)$ predictor convergence and $L^1(\mu)$
conditional-variance random-variable convergence). Counterexamples to the literal v1 variance
formulas and a joint non-vacuity witness are formalized in `DoubleStochasticExamples.lean`.
-/

public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal InnerProductSpace

section Helpers

private lemma tendsto_atBot_iff_nat_sub {α : Type*} [TopologicalSpace α]
    (f : ℤ → α) (t : ℤ) (L : α) :
    Tendsto f atBot (nhds L) ↔ Tendsto (fun n : ℕ ↦ f (t - (n : ℤ))) atTop (nhds L) := by
  refine ⟨fun h ↦ h.comp (tendsto_atBot.mpr fun b ↦
      eventually_atTop.mpr ⟨(t - b).toNat, fun n hn ↦ by omega⟩), fun h ↦ ?_⟩
  have hc : Tendsto (fun s : ℤ ↦ f (t - ((t - s).toNat : ℤ))) atBot (nhds L) :=
    h.comp (tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨t - (N : ℤ), fun s hs ↦ by omega⟩)
  exact hc.congr' (by filter_upwards [eventually_le_atBot t] with s hs; congr 1; omega)

private lemma norm_toLpOrZero_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] : ‖toLpOrZero μ (fun _ ↦ (1 : ℝ))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLpOrZero_eq_integral_sq (memLp_const (1 : ℝ))]; simp

private lemma toLpOrZero_sub' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω - g ω) = toLpOrZero μ f - toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω - g ω) 2 μ := hf.sub hg
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg,
    Lp.coeFn_sub (toLpOrZero μ f) (toLpOrZero μ g), coeFn_toLpOrZero_of_memLp hf,
    coeFn_toLpOrZero_of_memLp hg] with _ h1 hs hf' hg'
  rw [h1, hs, Pi.sub_apply, hf', hg']

private lemma memLp_fun_finsetSum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  convert memLp_finsetSum' s hf using 1; ext ω; simp only [Finset.sum_apply]

private lemma norm_sq_finset_sum_of_orthogonal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (s : Finset ι) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun h ↦ False.elim (h hi)), real_inner_self_eq_norm_sq]

private lemma summable_iff_summable_norm_sq_of_orthogonal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E}
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) : Summable v ↔ Summable (fun i ↦ ‖v i‖ ^ 2) := by
  rw [summable_iff_vanishing_norm, summable_iff_vanishing_norm]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨t, fun s hd ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← norm_sq_finset_sum_of_orthogonal horth s, sq]
    exact (mul_self_lt_mul_self (norm_nonneg _) (ht s hd)).trans_eq (Real.mul_self_sqrt hε.le)
  · obtain ⟨t, ht⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨t, fun s hd ↦ ?_⟩; have hlt := ht s hd
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← norm_sq_finset_sum_of_orthogonal horth s] at hlt
    nlinarith [norm_nonneg (∑ i ∈ s, v i)]

private lemma norm_sq_tsum_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℕ → E}
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    ‖∑' i : ℕ, v i‖ ^ 2 = ∑' i : ℕ, ‖v i‖ ^ 2 := by
  have hs := ((summable_iff_summable_norm_sq_of_orthogonal horth).mpr hv).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ((((continuous_norm.tendsto _).comp hs).pow 2).congr
    fun _ ↦ norm_sq_finset_sum_of_orthogonal horth _) hv.hasSum.tendsto_sum_nat

private lemma condExp_fun_finsetSum {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from by ext ω; simp only [Finset.sum_apply]]
  filter_upwards [condExp_finsetSum hf m] with _ hω; simpa only [Finset.sum_apply] using hω

private lemma condExp_fun_add {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω := by
  rw [show (fun ω ↦ f ω + g ω) = f + g from rfl]
  filter_upwards [condExp_add hf hg m] with _ hω; simpa only [Pi.add_apply] using hω

private lemma aestronglyMeasurable_fun_sum' {Ω ι : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_principalDet_of_mem {α : Type*} {mα : MeasurableSpace α} {p : ℕ}
    {φ : ℕ → ℤ → α → ℝ} {t s : ℤ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, Measurable[mα] (φ m r)) :
    Measurable[mα] (fun a ↦ principalDet p (fun m r ↦ φ m r a) t s) := by
  simp_rw [principalDet_def]; by_cases hlt : t < s
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]; simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).const_smul _
    simp_rw [principalMatrix_apply]; split_ifs with h1 h2
    · exact measurable_const
    · exact hφ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _
        (Finset.mem_Icc.mpr ⟨by omega, by have := (σ i).isLt; omega⟩)
    · exact measurable_const

private lemma measurable_fundamentalSol_of_mem {α : Type*} {mα : MeasurableSpace α} {p m : ℕ}
    {φ : ℕ → ℤ → α → ℝ} (hm : m ∈ Finset.Icc 1 p) {t s : ℤ}
    (hφ : ∀ j ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, Measurable[mα] (φ j r)) :
    Measurable[mα] (fun a ↦ fundamentalSol p (fun j r ↦ φ j r a) m t s) := by
  simp_rw [fundamentalSol_def]; by_cases hle : t ≤ s
  · simp [hle]
  · simp only [hle, ↓reduceIte]; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    refine Finset.measurable_sum _ fun r hr ↦ ?_; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    by_cases hst : s + (r : ℤ) ≤ t
    · exact (hφ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _ (Finset.mem_Icc.mpr ⟨by omega, hst⟩)
        ).mul (measurable_principalDet_of_mem fun j hj u hu ↦ hφ j hj u
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hu).1; omega,
            (Finset.mem_Icc.mp hu).2⟩))
    · simp only [principalDet_of_lt _ _ (not_le.mp hst), mul_zero]; exact measurable_const

end Helpers

/-! ### 4. Proposition 9: Unconditional Moments and Repaired Variance -/

section UnconditionalMomentsDSAR
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℝ}
  (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
  (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
  (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
    (fun ω (r : ℤ) ↦ ε r ω) μ)
include hξL2 hε hind

/-- Unconditional mean (eq. `first unconditional moment1`, Prop. 9):
$\mathbb{E}[y_t] = \phi_0 \sum_{n=0}^{\infty} \mathbb{E}[\xi(t, t - n)]$. -/
theorem integral_dsArWoldProcess (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    ∫ ω, dsArWoldProcess p φ φ₀ ε μ t ω ∂μ =
      φ₀ * ∑' n : ℕ, ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ := by
  have hunit := Summable.of_norm (hL2.2 t)
  have hdet : ∫ ω, (dsArDetLp p φ φ₀ μ t : Ω → ℝ) ω ∂μ =
      φ₀ * ∑' n : ℕ, ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ := by
    rw [dsArDetLp_eq_smul hunit φ₀, ← inner_const_one_Lp, inner_smul_right, dsArDetUnitLp_def,
      ← innerSL_apply_apply (𝕜 := ℝ), (innerSL ℝ (toLpOrZero μ (fun _ ↦ (1 : ℝ)))).map_tsum hunit]
    congr 1; exact tsum_congr fun n ↦ by
      simp only [innerSL_apply_apply, inner_const_one_Lp]
      exact integral_congr_ae (coeFn_toLpOrZero_of_memLp (hξL2 t _))
  rw [dsArWoldProcess_eq, dsArWoldLp_def,
    integral_congr_ae (Lp.coeFn_add (dsArDetLp p φ φ₀ μ t) (dsArRandLp p φ ε μ t))]
  simp only [Pi.add_apply]
  rw [integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
    hdet, integral_dsArRandLp_eq_zero hξL2 hε hind hL2.hasSecondOrderSummable t, add_zero]

private lemma inner_dsArDetUnitLp_dsArRandLp_eq_zero (hL2 : HasL2AbsSummableStochGreen p φ μ)
    (t : ℤ) : ⟪dsArDetUnitLp p φ μ t, dsArRandLp p φ ε μ t⟫_ℝ = 0 := by
  have hunit := Summable.of_norm (hL2.2 t)
  have hrand := (summable_dsArRandLp_iff hξL2 hε hind t).mpr (hL2.hasSecondOrderSummable.2 t)
  rw [dsArDetUnitLp_def, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
    (innerSL ℝ (dsArRandLp p φ ε μ t)).map_tsum hunit, tsum_congr fun n ↦ ?_, tsum_zero]
  simp only [innerSL_apply_apply]; rw [real_inner_comm, dsArRandLp_def,
    ← innerSL_apply_apply (𝕜 := ℝ), (innerSL ℝ _).map_tsum hrand, tsum_congr fun k ↦ ?_, tsum_zero]
  exact inner_principalDet_principalDet_mul_eps hξL2 hε hind t n k

/-- **Repaired Proposition 9 unconditional variance**:
$\mathrm{Var}(y_t) = \phi_0^2\,\mathrm{Var}\!\left(\sum_{n=0}^{\infty} \xi(t, t - n)\right) +
\sigma_\varepsilon^2 \sum_{n=0}^{\infty} \mathbb{E}[\xi^2(t, t - n)]$. -/
theorem prop_dsar_variance (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    Var[dsArWoldProcess p φ φ₀ ε μ t; μ] =
      φ₀ ^ 2 * Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] +
        σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
  have hsq := hL2.hasSecondOrderSummable; have hunit := Summable.of_norm (hL2.2 t)
  have hcov0 : cov[(dsArDetLp p φ φ₀ μ t : Ω → ℝ), (dsArRandLp p φ ε μ t : Ω → ℝ); μ] = 0 := by
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
      integral_dsArRandLp_eq_zero hξL2 hε hind hsq t, mul_zero, sub_zero]
    change ∫ ω, (dsArDetLp p φ φ₀ μ t : Ω → ℝ) ω * (dsArRandLp p φ ε μ t : Ω → ℝ) ω ∂μ = 0
    rw [show ∫ ω, (dsArDetLp p φ φ₀ μ t : Ω → ℝ) ω * (dsArRandLp p φ ε μ t : Ω → ℝ) ω ∂μ =
        ⟪dsArDetLp p φ φ₀ μ t, dsArRandLp p φ ε μ t⟫_ℝ from by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; simp only [conj_trivial, mul_comm]),
      dsArDetLp_eq_smul hunit φ₀, inner_smul_left, conj_trivial,
      inner_dsArDetUnitLp_dsArRandLp_eq_zero hξL2 hε hind hL2 t, mul_zero]
  have hvar_det : Var[(dsArDetLp p φ φ₀ μ t : Ω → ℝ); μ] =
      φ₀ ^ 2 * Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] := by
    rw [dsArDetLp_eq_smul hunit φ₀, variance_congr (Lp.coeFn_smul φ₀ (dsArDetUnitLp p φ μ t)),
      show (φ₀ • (dsArDetUnitLp p φ μ t : Ω → ℝ)) =
        fun ω ↦ φ₀ * (dsArDetUnitLp p φ μ t : Ω → ℝ) ω from rfl]
    exact variance_const_mul φ₀ (dsArDetUnitLp p φ μ t : Ω → ℝ) μ
  have hvar_rand : Var[(dsArRandLp p φ ε μ t : Ω → ℝ); μ] =
      σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
    rw [variance_eq_sub (Lp.memLp _), integral_dsArRandLp_eq_zero hξL2 hε hind hsq t]
    simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      ← norm_sq_Lp_eq_integral_sq] using norm_sq_dsArRandLp hξL2 hε hind hsq t
  rw [dsArWoldProcess_eq, dsArWoldLp_def,
    variance_congr (Lp.coeFn_add (dsArDetLp p φ φ₀ μ t) (dsArRandLp p φ ε μ t)),
    variance_add (Lp.memLp _) (Lp.memLp _), hcov0, mul_zero, add_zero, hvar_det, hvar_rand]

/-- Strict positivity of the DS-AR($p$) unconditional variance: $\mathrm{Var}(y_t) > 0$. -/
theorem variance_dsArWoldProcess_pos (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    0 < Var[dsArWoldProcess p φ φ₀ ε μ t; μ] := by
  rw [prop_dsar_variance hξL2 hε hind hL2 φ₀ t]
  have h0 : 1 ≤ ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
    simpa only [Nat.cast_zero, sub_zero, principalDet_self, one_pow, integral_const, probReal_univ,
      smul_eq_mul, mul_one] using (hL2.hasSecondOrderSummable.2 t).le_tsum 0
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  nlinarith [hε.sigmaSq_pos 0, mul_nonneg (sq_nonneg φ₀)
    (variance_nonneg (dsArDetUnitLp p φ μ t : Ω → ℝ) μ)]

/-- Zero-drift variance formula matching Proposition 9 when $\phi_0 = 0$. -/
theorem prop_dsar_variance_zero_drift (hsq : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    Var[dsArWoldProcess p φ 0 ε μ t; μ] =
      σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
  rw [dsArWoldProcess_eq, dsArWoldLp_def, dsArDetLp_zero_drift, zero_add,
    variance_eq_sub (Lp.memLp _), integral_dsArRandLp_eq_zero hξL2 hε hind hsq t]
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    ← norm_sq_Lp_eq_integral_sq] using norm_sq_dsArRandLp hξL2 hε hind hsq t

/-- Exact reduction of `prop_dsar_variance` to the sum-of-variances formula when
$\{\xi(t, t - n)\}$ are pairwise uncorrelated. -/
theorem prop_dsar_variance_of_uncorrelated (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ)
    (huncorr : ∀ n k : ℕ, n ≠ k →
      cov[fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)),
          fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)); μ] = 0) :
    Var[dsArWoldProcess p φ φ₀ ε μ t; μ] =
      φ₀ ^ 2 * (∑' n : ℕ, Var[fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)); μ]) +
        σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
  rw [prop_dsar_variance hξL2 hε hind hL2 φ₀ t]; congr 2
  let oneLp : Lp ℝ 2 μ := toLpOrZero μ (fun _ ↦ (1 : ℝ))
  let m (n : ℕ) : ℝ := ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ
  let c (n : ℕ) : Lp ℝ 2 μ :=
    toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) - m n • oneLp
  have hunit := Summable.of_norm (hL2.2 t)
  have h1 : ⟪oneLp, oneLp⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_toLpOrZero_one, one_pow]
  have hc_sum : HasSum c (dsArDetUnitLp p φ μ t - (∑' n : ℕ, m n) • oneLp) :=
    hunit.hasSum.sub ((hL2.hasFirstOrderAbsSummable.2 t).of_abs.hasSum.smul_const oneLp)
  have hm_eq : ∀ n : ℕ, ⟪oneLp, toLpOrZero μ
      (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))⟫_ℝ = m n := fun n ↦ by
    rw [inner_const_one_Lp]; exact integral_congr_ae (coeFn_toLpOrZero_of_memLp (hξL2 t _))
  have hc_inner : ∀ n k : ℕ, ⟪c n, c k⟫_ℝ =
      cov[fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)),
          fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)); μ] := fun n k ↦ by
    have hnk_one : ⟪toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))),
        oneLp⟫_ℝ = m n := by rw [real_inner_comm]; exact hm_eq n
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, conj_trivial, h1, hm_eq k, hnk_one,
      inner_toLpOrZero_eq_integral (hξL2 t _) (hξL2 t _), covariance_eq_sub (hξL2 t _) (hξL2 t _)]
    change _ = (∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) ∂μ) - m n * m k; ring
  have horth : ∀ n k : ℕ, n ≠ k → ⟪c n, c k⟫_ℝ = 0 := fun n k hnk ↦ by
    rw [hc_inner n k, huncorr n k hnk]
  have hmean_unit : ∫ ω, (dsArDetUnitLp p φ μ t : Ω → ℝ) ω ∂μ = ∑' n : ℕ, m n := by
    rw [← inner_const_one_Lp, dsArDetUnitLp_def, ← innerSL_apply_apply (𝕜 := ℝ),
      (innerSL ℝ oneLp).map_tsum hunit]
    exact tsum_congr fun n ↦ by simpa only [innerSL_apply_apply] using hm_eq n
  have hvar_norm : Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] =
      ‖dsArDetUnitLp p φ μ t - (∑' n : ℕ, m n) • oneLp‖ ^ 2 := by
    have hu1 : ⟪oneLp, dsArDetUnitLp p φ μ t⟫_ℝ = ∑' n : ℕ, m n := by
      rw [inner_const_one_Lp, hmean_unit]
    have hu2 : ⟪dsArDetUnitLp p φ μ t, oneLp⟫_ℝ = ∑' n : ℕ, m n := by rw [real_inner_comm, hu1]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, norm_sq_Lp_eq_integral_sq, hu1, hu2, h1,
      variance_eq_sub (Lp.memLp _), hmean_unit]
    simp only [Pi.pow_apply]; ring
  rw [hvar_norm, ← hc_sum.tsum_eq, norm_sq_tsum_of_orthogonal horth
    ((summable_iff_summable_norm_sq_of_orthogonal horth).mp hc_sum.summable)]
  exact tsum_congr fun n ↦ by
    rw [← real_inner_self_eq_norm_sq, hc_inner n n, covariance_self (hξL2 t _).aemeasurable]

/-- **Bundled Proposition 9 (`\label{PROPABSSUM1}`, repaired)**: mean, tail limits, repaired
unconditional variance, and strict positivity. -/
theorem prop_dsar_unconditional_moments (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    ∫ ω, dsArWoldProcess p φ φ₀ ε μ t ω ∂μ =
      φ₀ * ∑' n : ℕ, ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, principalDet p (fun m r ↦ φ m r ω) t s ∂μ) atBot (nhds 0) ∧
    Var[dsArWoldProcess p φ φ₀ ε μ t; μ] =
      φ₀ ^ 2 * Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] +
        σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ ∧
    0 < Var[dsArWoldProcess p φ φ₀ ε μ t; μ] ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) atBot (nhds 0) :=
  ⟨integral_dsArWoldProcess hξL2 hε hind hL2 φ₀ t,
    hL2.hasFirstOrderAbsSummable.tendsto_atBot_zero t,
    prop_dsar_variance hξL2 hε hind hL2 φ₀ t,
    variance_dsArWoldProcess_pos hξL2 hε hind hL2 φ₀ t,
    hL2.hasSecondOrderSummable.tendsto_atBot_zero t⟩

end UnconditionalMomentsDSAR

/-! ### 5. Proposition 10: Optimal Conditional Predictor, Forecast Error, and Repaired Variance -/

section ConditionalPredictionDSAR
variable {Ω : Type*}

/-- $\sigma$-algebra generated by the entire AR coefficient process $\{\phi_{mr}\}$. -/
abbrev coeffSigmaAlgebra (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) inferInstance

/-- $\sigma$-algebra generated by future innovations $\{\varepsilon_r : r > s\}$. -/
abbrev futureEpsSigmaAlgebra (ε : ℤ → Ω → ℝ) (s : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : {r : ℤ // s < r}) ↦ ε r.1 ω) inferInstance

/-- $\sigma$-algebra generated by future AR coefficients $\{\phi_{mr} : r > s\}$. -/
abbrev futureCoeffSigmaAlgebra (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (m : Fin p) (r : {r : ℤ // s < r}) ↦ φ ((m : ℕ) + 1) r.1 ω) inferInstance

/-- Concrete finite-observation $\sigma$-algebra $\sigma(\{y_s, \dots, y_{s+1-p}\} \cup
\bigcup_{m=1}^p \{\phi_{m,s}, \phi_{m,s-1}, \dots, \phi_{m,s+1-p_m}\})$ for Proposition 10
(`PROBOPTPRED`). -/
abbrev dsarObsSigmaAlgebra (p : ℕ) (pm : Fin p → ℕ) (y : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
      (fun ω (m : Fin p) ↦ y (s + 1 - ((m : ℕ) + 1 : ℤ)) ω) inferInstance ⊔
    MeasurableSpace.comap
      (fun ω (m : Fin p) (l : Fin (pm m)) ↦ φ ((m : ℕ) + 1) (s - (l : ℤ)) ω) inferInstance

/-- Definitional equation for `coeffSigmaAlgebra`. -/
theorem coeffSigmaAlgebra_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) :
    coeffSigmaAlgebra p φ =
      MeasurableSpace.comap (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) inferInstance :=
  rfl

/-- Definitional equation for `futureEpsSigmaAlgebra`. -/
theorem futureEpsSigmaAlgebra_def (ε : ℤ → Ω → ℝ) (s : ℤ) :
    futureEpsSigmaAlgebra ε s =
      MeasurableSpace.comap (fun ω (r : {r : ℤ // s < r}) ↦ ε r.1 ω) inferInstance :=
  rfl

/-- Definitional equation for `futureCoeffSigmaAlgebra`. -/
theorem futureCoeffSigmaAlgebra_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ) :
    futureCoeffSigmaAlgebra p φ s =
      MeasurableSpace.comap
        (fun ω (m : Fin p) (r : {r : ℤ // s < r}) ↦ φ ((m : ℕ) + 1) r.1 ω) inferInstance :=
  rfl

/-- Definitional equation for `dsarObsSigmaAlgebra`. -/
theorem dsarObsSigmaAlgebra_def (p : ℕ) (pm : Fin p → ℕ) (y : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ) :
    dsarObsSigmaAlgebra p pm y φ s =
      MeasurableSpace.comap
          (fun ω (m : Fin p) ↦ y (s + 1 - ((m : ℕ) + 1 : ℤ)) ω) inferInstance ⊔
        MeasurableSpace.comap
          (fun ω (m : Fin p) (l : Fin (pm m)) ↦ φ ((m : ℕ) + 1) (s - (l : ℤ)) ω)
          inferInstance :=
  rfl

section CondPredProofs
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma condVar_mul_aestronglyMeasurable_right {mFs : MeasurableSpace Ω}
    {X Z : Ω → ℝ} (hX : MemLp X 2 μ) (hXZ : MemLp (fun ω ↦ X ω * Z ω) 2 μ)
    (hZm : AEStronglyMeasurable[mFs] Z μ) :
    Var[fun ω ↦ X ω * Z ω; μ | mFs] =ᵐ[μ] fun ω ↦ Var[X; μ | mFs] ω * (Z ω) ^ 2 := by
  have hsq_eq : ((X * Z) - μ[X * Z | mFs]) ^ 2 =ᵐ[μ]
      (fun ω ↦ (X ω - μ[X | mFs] ω) ^ 2) * (Z * Z) := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right hZm (hXZ.integrable one_le_two)
      (hX.integrable one_le_two)] with _ hω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply] at hω ⊢; rw [hω]; ring
  rw [show (fun ω ↦ X ω * Z ω) = X * Z from rfl, condVar,
    show (fun ω ↦ Var[X; μ | mFs] ω * (Z ω) ^ 2) = Var[X; μ | mFs] * (Z * Z) from
      funext fun _ ↦ by simp only [Pi.mul_apply, sq]]
  exact (condExp_congr_ae hsq_eq).trans (condExp_mul_of_aestronglyMeasurable_right (hZm.mul hZm)
    (((hXZ.sub (hXZ.condExp one_le_two)).integrable_sq).congr hsq_eq)
    ((hX.sub (hX.condExp one_le_two)).integrable_sq))

private lemma condCov_mul_aestronglyMeasurable_right {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hYZ : MemLp (fun ω ↦ Y ω * Z ω) 2 μ) (hZm : AEStronglyMeasurable[mFs] Z μ) :
    cov[X, fun ω ↦ Y ω * Z ω; μ | mFs] =ᵐ[μ] fun ω ↦ cov[X, Y; μ | mFs] ω * Z ω := by
  have hYZ' : MemLp (Y * Z) 2 μ := hYZ
  have hXYZ_int : Integrable ((X * Y) * Z) μ := by
    convert hX.integrable_mul hYZ' using 1; ext ω; simp only [Pi.mul_apply]; ring
  rw [show (fun ω ↦ Y ω * Z ω) = Y * Z from rfl]
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hmFs hX hYZ',
    condCov_ae_eq_condExp_mul_sub_mul_condExp hmFs hX hY,
    condExp_congr_ae (m := mFs) (show X * (Y * Z) = (X * Y) * Z from by
      ext ω; simp only [Pi.mul_apply]; ring).eventuallyEq,
    condExp_mul_of_aestronglyMeasurable_right hZm hXYZ_int (hX.integrable_mul hY),
    condExp_mul_of_aestronglyMeasurable_right hZm (hYZ'.integrable one_le_two)
      (hY.integrable one_le_two)] with _ h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5]; ring

omit [IsProbabilityMeasure μ] in
private lemma dsar_explicit_rep_ae {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ}
    (hy : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ) {s t : ℤ} (hst : s < t) :
    y t =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 p,
        fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) +
      φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r) +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) := by
  have hrep := arma_explicit_rep_eventually (F := ae μ) (p := p) (q := 0) (φ := φ)
    (θ := fun _ _ _ ↦ 0) (drift := fun _ _ ↦ φ₀) (y := y) (ε := ε) (fun r _ ↦ by
      filter_upwards [solvesTVARMA_dsar_iff.mp hy r] with ω hω
      simpa only [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, add_zero]
        using hω) hst
  filter_upwards [hrep] with _ hω
  simp only [principalDet_eval, fundamentalSol_eval, maHessenbergCoeff_eval,
    obsMaHessenbergCoeff_eval, Nat.cast_zero, sub_zero,
    Finset.Icc_eq_empty (by omega : ¬ s + 1 ≤ s), Finset.sum_empty, add_zero,
    maHessenbergCoeff_def, Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0)] at hω
  rw [hω, Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma coeffSigmaAlgebra_le {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r)) :
    coeffSigmaAlgebra p φ ≤ mΩ :=
  (Measurable.of_eval fun m : Fin p ↦ Measurable.of_eval fun r : ℤ ↦
    hφm ((m : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) r).comap_le

private lemma futureEpsSigmaAlgebra_le {ε : ℤ → Ω → ℝ}
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r)) (s : ℤ) : futureEpsSigmaAlgebra ε s ≤ mΩ :=
  (Measurable.of_eval fun r : {r : ℤ // s < r} ↦ hεm r.1).comap_le

private lemma measurable_phi_coeff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {m : ℕ} (hm : m ∈ Finset.Icc 1 p) (r : ℤ) : Measurable[coeffSigmaAlgebra p φ] (φ m r) := by
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  let g : Ω → Fin p → ℤ → ℝ := fun ω k u ↦ φ ((k : ℕ) + 1) u ω
  have h : Measurable[coeffSigmaAlgebra p φ] (fun ω ↦ g ω ⟨m - 1, by omega⟩ r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply (⟨m - 1, by omega⟩ : Fin p)).comp
      (comap_measurable g))
  exact (show φ m r = fun ω ↦ g ω ⟨m - 1, by omega⟩ r from
    funext fun ω ↦ congrArg₂ (φ · · ω) (Nat.sub_add_cancel hm1).symm rfl) ▸ h

private lemma stronglyMeasurable_eps_future {ε : ℤ → Ω → ℝ} {s r : ℤ} (hsr : s < r) :
    StronglyMeasurable[futureEpsSigmaAlgebra ε s] (ε r) := by
  let g : Ω → {u : ℤ // s < u} → ℝ := fun ω u ↦ ε u.1 ω
  exact ((measurable_pi_apply (⟨r, hsr⟩ : {u : ℤ // s < u})).comp
    (comap_measurable g)).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
private lemma memLp_principalDet_mul_eps_of_future_indep {mFs : MeasurableSpace Ω}
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℝ} {s : ℤ}
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra p φ) μ)
    (t : ℤ) {r : ℤ} (hsr : s < r) :
    MemLp (fun ω ↦ principalDet p (fun m u ↦ φ m u ω) t r * ε r ω) 2 μ := by
  have hi : IndepFun (fun ω ↦ principalDet p (fun m u ↦ φ m u ω) t r) (ε r) μ := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le hindFut (stronglyMeasurable_eps_future hsr).measurable.comap_le
      ((measurable_principalDet_of_mem (p := p) (φ := φ) (t := t) (s := r) fun m hm u _ ↦
        measurable_phi_coeff hm u).comap_le.trans le_sup_right)).symm
  have hi2 := hi.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  refine (memLp_two_iff_integrable_sq
    ((hξL2 t r).aestronglyMeasurable.mul (hε.memLp r).aestronglyMeasurable)).mpr ?_
  convert hi2.integrable_mul (hξL2 t r).integrable_sq (hε.memLp r).integrable_sq using 1
  ext ω; simp only [Function.comp_apply, Pi.mul_apply, id_eq]; ring

private lemma condExp_future_rand_eq_zero {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℝ} {s t : ℤ}
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r))
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra p φ) μ) :
    μ[fun ω ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω |
        mFs ⊔ coeffSigmaAlgebra p φ] =ᵐ[μ] 0 := by
  let mG := mFs ⊔ coeffSigmaAlgebra p φ
  have hmG : mG ≤ mΩ := sup_le hmFs (coeffSigmaAlgebra_le hφm)
  have hterm : ∀ r ∈ Finset.Icc (s + 1) t,
      μ[fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t r * ε r ω | mG] =ᵐ[μ] 0 := fun r hr ↦ by
    have hsr : s < r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hξm : StronglyMeasurable[mG] (fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t r) :=
      (measurable_principalDet_of_mem (p := p) (φ := φ) (t := t) (s := r) fun m hm u _ ↦
        measurable_phi_coeff hm u).stronglyMeasurable.mono le_sup_right
    rw [show (fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) =
      (fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t r) * ε r from rfl]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hξm
        ((memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t hsr).integrable one_le_two)
        ((hε.memLp r).integrable one_le_two),
      condExp_indep_eq (futureEpsSigmaAlgebra_le hεm s) hmG (stronglyMeasurable_eps_future hsr)
        hindFut] with _ h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, hε.integral_eq_zero r, mul_zero]
  filter_upwards [condExp_fun_finsetSum (m := mG) (Finset.Icc (s + 1) t)
      (fun r ω ↦ principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) fun r hr ↦
      (memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
        (by have := (Finset.mem_Icc.mp hr).1; omega)).integrable one_le_two,
    (ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with _ h1 h2
  rw [h1]; exact Finset.sum_eq_zero fun r hr ↦ h2 r hr

/-- **Proposition 10 (`\label{PROBOPTPRED}`, optimal predictor)**:
$\mathbb{E}[y_t \mid \mathcal{F}_s] = \sum_{m=1}^p \mathbb{E}[\xi^{(m)}(t, s) \mid \mathcal{F}_s]\,
y_{s+1-m} + \phi_0 \sum_{r=s+1}^t \mathbb{E}[\xi(t, r) \mid \mathcal{F}_s]$. -/
theorem prop_dsar_opt_pred {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ} {σSq : ℝ} {s t : ℤ} (hst : s < t)
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r))
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hy : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ)
    (hy_meas : ∀ m ∈ Finset.Icc 1 p, AEStronglyMeasurable[mFs] (y (s + 1 - (m : ℤ))) μ)
    (hfund_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s) μ)
    (hHy_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra p φ) μ) :
    μ[y t | mFs] =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 p,
        μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mFs] ω * y (s + 1 - (m : ℤ)) ω) +
      φ₀ * ∑ r ∈ Finset.Icc (s + 1) t,
        μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mFs] ω := by
  let H (ω : Ω) : ℝ := ∑ m ∈ Finset.Icc 1 p,
    fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω
  let D (ω : Ω) : ℝ := φ₀ * ∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r
  let R (ω : Ω) : ℝ := ∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω
  have hmG : mFs ⊔ coeffSigmaAlgebra p φ ≤ mΩ := sup_le hmFs (coeffSigmaAlgebra_le hφm)
  have hH_int : Integrable H μ := integrable_finsetSum _ hHy_int
  have hD_int : Integrable D μ := (integrable_finsetSum (Finset.Icc (s + 1) t) fun r _ ↦
    (hξL2 t r).integrable one_le_two).const_mul φ₀
  have hR_int : Integrable R μ :=
    integrable_finsetSum (Finset.Icc (s + 1) t) fun r hr ↦
      (memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
        (by have := (Finset.mem_Icc.mp hr).1; omega)).integrable one_le_two
  have hR0 : μ[R | mFs] =ᵐ[μ] 0 :=
    (condExp_condExp_of_le (μ := μ) le_sup_left hmG).symm.trans <|
      (condExp_congr_ae (condExp_future_rand_eq_zero hmFs hφm hεm hξL2 hε hindFut)).trans
        (by rw [condExp_zero])
  have hrep : y t =ᵐ[μ] (H + D) + R := dsar_explicit_rep_ae hy hst
  filter_upwards [condExp_congr_ae (m := mFs) hrep,
    condExp_add (hH_int.add hD_int) hR_int mFs, condExp_add hH_int hD_int mFs,
    condExp_fun_finsetSum (m := mFs) (Finset.Icc 1 p) _ hHy_int,
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm ↦
      condExp_mul_of_aestronglyMeasurable_right (hy_meas m hm) (hHy_int m hm) (hfund_int m hm),
    condExp_smul (m := mFs) φ₀ (fun ω ↦ ∑ r ∈ Finset.Icc (s + 1) t,
      principalDet p (fun j u ↦ φ j u ω) t r),
    condExp_fun_finsetSum (m := mFs) (Finset.Icc (s + 1) t) _ fun r _ ↦
      (hξL2 t r).integrable one_le_two, hR0] with ω h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Pi.add_apply, Pi.zero_apply] at h2 h3 h8
  rw [h1, h2, h3, h8, add_zero, show μ[H | mFs] ω = _ from h4]
  change (∑ m ∈ Finset.Icc 1 p, _) + μ[φ₀ • fun ω' ↦ ∑ r ∈ Finset.Icc (s + 1) t,
    principalDet p (fun j u ↦ φ j u ω') t r | mFs] ω = _
  rw [h6, Pi.smul_apply, smul_eq_mul, h7]; congr 1
  exact Finset.sum_congr rfl fun m hm ↦ by
    change μ[(fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s) * y (s + 1 - (m : ℤ)) | mFs] ω
      = _; exact h5 m hm

/-- **Proposition 10 (`\label{PROBOPTPRED}`, forecast error decomposition and unbiasedness)**. -/
theorem prop_dsar_forecast_error {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ} {σSq : ℝ} {s t : ℤ} (hst : s < t)
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r))
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hy : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ)
    (hy_meas : ∀ m ∈ Finset.Icc 1 p, AEStronglyMeasurable[mFs] (y (s + 1 - (m : ℤ))) μ)
    (hfund_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s) μ)
    (hHy_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra p φ) μ) :
    (fun ω ↦ y t ω - μ[y t | mFs] ω) =ᵐ[μ] (fun ω ↦
      φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, (principalDet p (fun j u ↦ φ j u ω) t r -
        μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mFs] ω)) +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) +
      (∑ m ∈ Finset.Icc 1 p, (fundamentalSol p (fun j u ↦ φ j u ω) m t s -
        μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mFs] ω) *
          y (s + 1 - (m : ℤ)) ω)) ∧
    ∫ ω, (y t ω - μ[y t | mFs] ω) ∂μ = 0 := by
  have hyt_int : Integrable (y t) μ :=
    ((integrable_finsetSum _ hHy_int).add
      ((integrable_finsetSum _ fun r _ ↦ (hξL2 t r).integrable one_le_two).const_mul φ₀)).add
      (integrable_finsetSum (Finset.Icc (s + 1) t) fun r hr ↦
        (memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
          (by have := (Finset.mem_Icc.mp hr).1; omega)).integrable one_le_two) |>.congr
      (dsar_explicit_rep_ae hy hst).symm
  refine ⟨?_, by rw [integral_sub hyt_int integrable_condExp, integral_condExp hmFs, sub_self]⟩
  filter_upwards [dsar_explicit_rep_ae hy hst,
    prop_dsar_opt_pred hmFs hst hφm hεm hξL2 hε hy hy_meas hfund_int hHy_int hindFut]
    with _ hrep hpred
  rw [hrep, hpred]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]; ring

/-- Conditional variance of $y_t$ equals the conditional variance of its forecast error
$\mathbb{FE}_{t,s} = y_t - \mathbb{E}[y_t \mid \mathcal{F}_s]$ (Prop. 10, lines 1280–1282). -/
theorem condVar_eq_condVar_forecast_error {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {y : ℤ → Ω → ℝ} (t : ℤ) (hyL2 : MemLp (y t) 2 μ) :
    Var[y t; μ | mFs] =ᵐ[μ] Var[y t - μ[y t | mFs]; μ | mFs] := by
  have hcov0 : cov[y t, μ[y t | mFs]; μ | mFs] = 0 := by
    rw [condCov_comm]
    exact condCov_of_stronglyMeasurable_left (hm := hmFs) stronglyMeasurable_condExp
      integrable_condExp
  have hvar0 : Var[μ[y t | mFs]; μ | mFs] = 0 :=
    condVar_of_stronglyMeasurable_eq_zero (hm := hmFs) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condVar_sub_ae (m := mFs) hyL2 (hyL2.condExp one_le_two)] with _ hω
  rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hcov0, hvar0, Pi.zero_apply, smul_zero, sub_zero,
    add_zero] at hω; exact hω.symm

/-- **Repaired Proposition 10 (`\label{PROBOPTPRED}`, conditional variance)**:
$\mathrm{Var}(y_t \mid \mathcal{F}_s) = \mathrm{Var}\!\left(\phi_0 \sum_{r=s+1}^t \xi(t, r) +
\sum_{m=1}^p \xi^{(m)}(t, s)\,y_{s+1-m} \,\middle|\, \mathcal{F}_s\right) +
\sigma_\varepsilon^2 \sum_{r=s+1}^t \mathbb{E}[\xi^2(t, r) \mid \mathcal{F}_s]$. -/
theorem prop_dsar_cond_variance {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ} {σSq : ℝ} {s t : ℤ} (hst : s < t)
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r))
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hy : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ)
    (hy_meas : ∀ m ∈ Finset.Icc 1 p, AEStronglyMeasurable[mFs] (y (s + 1 - (m : ℤ))) μ)
    (hHy_L2 : ∀ m ∈ Finset.Icc 1 p,
      MemLp (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) 2 μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra p φ) μ) :
    Var[y t; μ | mFs] =ᵐ[μ] fun ω ↦
      Var[fun ω' ↦ φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω') t r) +
        (∑ m ∈ Finset.Icc 1 p, fundamentalSol p (fun j u ↦ φ j u ω') m t s *
          y (s + 1 - (m : ℤ)) ω'); μ | mFs] ω +
      σSq * ∑ r ∈ Finset.Icc (s + 1) t,
        μ[fun ω' ↦ (principalDet p (fun j u ↦ φ j u ω') t r) ^ 2 | mFs] ω := by
  let mG := mFs ⊔ coeffSigmaAlgebra p φ
  have hmG : mG ≤ mΩ := sup_le hmFs (coeffSigmaAlgebra_le hφm)
  let I := Finset.Icc (s + 1) t
  let ξ (r : ℤ) (ω : Ω) : ℝ := principalDet p (fun j u ↦ φ j u ω) t r
  let A (ω : Ω) : ℝ := φ₀ * (∑ r ∈ I, ξ r ω) +
    (∑ m ∈ Finset.Icc 1 p, fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω)
  let R (ω : Ω) : ℝ := ∑ r ∈ I, ξ r ω * ε r ω
  have hA_L2 : MemLp A 2 μ :=
    ((memLp_fun_finsetSum I _ fun r _ ↦ hξL2 t r).const_mul φ₀).add (memLp_fun_finsetSum _ _ hHy_L2)
  have hR_L2 : MemLp R 2 μ := memLp_fun_finsetSum I _ fun r hr ↦
    memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
      (by have := (Finset.mem_Icc.mp hr).1; omega)
  have hξmG : ∀ r : ℤ, StronglyMeasurable[mG] (ξ r) := fun r ↦
    (measurable_principalDet_of_mem (p := p) (φ := φ) (t := t) (s := r) fun m hm u _ ↦
      measurable_phi_coeff hm u).stronglyMeasurable.mono le_sup_right
  have hAm : AEStronglyMeasurable[mG] A μ := by
    have h1 : AEStronglyMeasurable[mG] (fun ω ↦ φ₀ * ∑ r ∈ I, ξ r ω) μ :=
      ((Finset.stronglyMeasurable_sum I fun r _ ↦ hξmG r).const_smul φ₀).aestronglyMeasurable.congr
        (ae_of_all _ fun _ ↦ by simp [Finset.sum_apply])
    have h2 : AEStronglyMeasurable[mG] (fun ω ↦ ∑ m ∈ Finset.Icc 1 p,
        fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) μ :=
      aestronglyMeasurable_fun_sum' (Finset.Icc 1 p) fun m hm ↦
        (((measurable_fundamentalSol_of_mem (φ := φ) (t := t) (s := s) hm fun j hj u _ ↦
          measurable_phi_coeff hj u).stronglyMeasurable.mono le_sup_right).aestronglyMeasurable
            (μ := μ)).mul (AEStronglyMeasurable.mono le_sup_left (hy_meas m hm))
    exact h1.add h2
  have hR0_G : μ[R | mG] =ᵐ[μ] 0 := condExp_future_rand_eq_zero hmFs hφm hεm hξL2 hε hindFut
  have hR0_Fs : μ[R | mFs] =ᵐ[μ] 0 :=
    (condExp_condExp_of_le (μ := μ) le_sup_left hmG).symm.trans <|
      (condExp_congr_ae hR0_G).trans (by rw [condExp_zero])
  have hcov0 : cov[A, R; μ | mFs] =ᵐ[μ] 0 := by
    have hAR0_G : μ[A * R | mG] =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hAm (hA_L2.integrable_mul hR_L2)
        (hR_L2.integrable one_le_two), hR0_G] with _ h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hAR0_Fs : μ[A * R | mFs] =ᵐ[μ] 0 :=
      (condExp_condExp_of_le (μ := μ) le_sup_left hmG).symm.trans <|
        (condExp_congr_ae hAR0_G).trans (by rw [condExp_zero])
    filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hmFs hA_L2 hR_L2, hAR0_Fs, hR0_Fs]
      with _ h1 h2 h3
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, mul_zero, sub_zero]
  have hR2_G : μ[R ^ 2 | mG] =ᵐ[μ] fun ω ↦ σSq * ∑ r ∈ I, (ξ r ω) ^ 2 := by
    have hR2_eq : R ^ 2 = fun ω ↦ ∑ r₁ ∈ I, ∑ r₂ ∈ I, ((ξ r₁ * ξ r₂) * (ε r₁ * ε r₂)) ω := by
      ext ω; simp only [Pi.pow_apply, Pi.mul_apply, R, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_pair : ∀ r₁ ∈ I, ∀ r₂ ∈ I,
        Integrable ((ξ r₁ * ξ r₂) * (ε r₁ * ε r₂)) μ := fun r₁ hr₁ r₂ hr₂ ↦ by
      have h1 := memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
        (by have := (Finset.mem_Icc.mp hr₁).1; omega : s < r₁)
      have h2 := memLp_principalDet_mul_eps_of_future_indep hξL2 hε hindFut t
        (by have := (Finset.mem_Icc.mp hr₂).1; omega : s < r₂)
      convert h1.integrable_mul h2 using 1; ext ω; simp only [Pi.mul_apply]; ring
    have hpair : ∀ r₁ ∈ I, ∀ r₂ ∈ I,
        μ[(ξ r₁ * ξ r₂) * (ε r₁ * ε r₂) | mG] =ᵐ[μ]
          fun ω ↦ if r₁ = r₂ then σSq * (ξ r₁ ω) ^ 2 else 0 := fun r₁ hr₁ r₂ hr₂ ↦ by
      have hsr₁ : s < r₁ := by have := (Finset.mem_Icc.mp hr₁).1; omega
      have hsr₂ : s < r₂ := by have := (Finset.mem_Icc.mp hr₂).1; omega
      have he_int : Integrable (ε r₁ * ε r₂) μ := (hε.memLp r₁).integrable_mul (hε.memLp r₂)
      filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hξmG r₁).mul (hξmG r₂))
          (hint_pair r₁ hr₁ r₂ hr₂) he_int,
        condExp_indep_eq (futureEpsSigmaAlgebra_le hεm s) hmG
          ((stronglyMeasurable_eps_future hsr₁).mul (stronglyMeasurable_eps_future hsr₂))
          hindFut] with _ h1 h2
      simp only [Pi.mul_apply] at h1 h2 ⊢; rw [h1, h2]
      split_ifs with heq
      · subst heq; rw [show ∫ ω', ε r₁ ω' * ε r₁ ω' ∂μ = σSq from by
          simpa only [sq] using hε.integral_sq_eq r₁, sq]; ring
      · rw [hε.integral_mul_eq_zero heq, mul_zero]
    rw [hR2_eq]
    filter_upwards [condExp_fun_finsetSum (m := mG) I _ (fun r₁ hr₁ ↦
        integrable_finsetSum I (hint_pair r₁ hr₁)),
      (ae_ball_iff (Finset.countable_toSet I)).mpr fun r₁ hr₁ ↦
        condExp_fun_finsetSum (m := mG) I _ (hint_pair r₁ hr₁),
      (ae_ball_iff (Finset.countable_toSet I)).mpr fun r₁ hr₁ ↦
        (ae_ball_iff (Finset.countable_toSet I)).mpr (hpair r₁ hr₁)] with _ h1 h2 h3
    rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [h2 r₁ hr₁, Finset.sum_congr rfl fun r₂ hr₂ ↦ h3 r₁ hr₁ r₂ hr₂,
      Finset.sum_eq_single r₁ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun h ↦ False.elim (h hr₁)), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hvarR : Var[R; μ | mFs] =ᵐ[μ] fun ω ↦ σSq * ∑ r ∈ I, μ[fun ω' ↦ (ξ r ω') ^ 2 | mFs] ω := by
    have hR2_Fs : μ[R ^ 2 | mFs] =ᵐ[μ] fun ω ↦ σSq * ∑ r ∈ I, μ[fun ω' ↦ (ξ r ω') ^ 2 | mFs] ω :=
      (condExp_condExp_of_le (μ := μ) le_sup_left hmG).symm.trans <|
        (condExp_congr_ae hR2_G).trans <| by
          filter_upwards [condExp_smul (m := mFs) σSq (fun ω ↦ ∑ r ∈ I, (ξ r ω) ^ 2),
            condExp_fun_finsetSum (m := mFs) I _ fun r _ ↦ (hξL2 t r).integrable_sq] with ω h1 h2
          change μ[σSq • fun ω' ↦ ∑ r ∈ I, (ξ r ω') ^ 2 | mFs] ω = _
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hmFs hR_L2, hR2_Fs, hR0_Fs]
      with _ h1 h2 h3
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.zero_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3]; norm_num
  have hyt_eq : y t =ᵐ[μ] A + R := (dsar_explicit_rep_ae hy hst).mono fun _ hω ↦ by
    simp only [Pi.add_apply, A, R, ξ, I]; linarith
  filter_upwards [condVar_congr_ae (m := mFs) hyt_eq, condVar_add_ae (m := mFs) hA_L2 hR_L2,
    hcov0, hvarR] with _ h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h2 h3 ⊢
  rw [h1, h2, h3, smul_zero, add_zero, h4]

/-- Exact agreement with Proposition 10's printed formula in the one-step-ahead AR(1) case
($p = 1$, $t = s + 1$). -/
theorem prop_dsar_cond_variance_one_step_arOne {mFs : MeasurableSpace Ω} (hmFs : mFs ≤ mΩ)
    {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ} {σSq : ℝ} (s : ℤ)
    (hφm : ∀ r : ℤ, Measurable[mΩ] (φ 1 r)) (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hy : SolvesTVARMA 1 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ)
    (hys_meas : AEStronglyMeasurable[mFs] (y s) μ)
    (hφL2 : MemLp (φ 1 (s + 1)) 2 μ) (hHy_L2 : MemLp (fun ω ↦ φ 1 (s + 1) ω * y s ω) 2 μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s) (mFs ⊔ coeffSigmaAlgebra 1 φ) μ) :
    Var[y (s + 1); μ | mFs] =ᵐ[μ] fun ω ↦
      φ₀ ^ 2 * Var[fun ω' ↦ principalDet 1 (fun m r ↦ φ m r ω') (s + 1) (s + 1); μ | mFs] ω +
      σSq * μ[fun ω' ↦ (principalDet 1 (fun m r ↦ φ m r ω') (s + 1) (s + 1)) ^ 2 | mFs] ω +
      Var[fun ω' ↦ fundamentalSol 1 (fun m r ↦ φ m r ω') 1 (s + 1) s; μ | mFs] ω * (y s ω) ^ 2 := by
  have hfund_eq : ∀ ω, fundamentalSol 1 (fun m r ↦ φ m r ω) 1 (s + 1) s = φ 1 (s + 1) ω :=
    fun ω ↦ by rw [fundamentalSol_def]; simp [show ¬ s + 1 ≤ s by omega]
  have hmain := prop_dsar_cond_variance hmFs (by omega : s < s + 1)
    (fun m hm r ↦ by
      obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
      exact hφm r) hεm hξL2 hε hy
    (fun m hm ↦ by
      obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
      simpa only [Nat.cast_one, add_sub_cancel_right] using hys_meas)
    (fun m hm ↦ by
      obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
      simpa only [hfund_eq, Nat.cast_one, add_sub_cancel_right] using hHy_L2) hindFut
  have hA_eq : (fun ω ↦ φ₀ * (∑ r ∈ Finset.Icc (s + 1) (s + 1),
      principalDet 1 (fun j u ↦ φ j u ω) (s + 1) r) +
      (∑ m ∈ Finset.Icc 1 1, fundamentalSol 1 (fun j u ↦ φ j u ω) m (s + 1) s *
        y (s + 1 - (m : ℤ)) ω)) = (fun _ ↦ φ₀) + (fun ω ↦ φ 1 (s + 1) ω * y s ω) := by
    ext ω; simp only [Finset.Icc_self, Finset.sum_singleton, principalDet_self, mul_one,
      hfund_eq, Nat.cast_one, add_sub_cancel_right, Pi.add_apply]
  filter_upwards [hmain, condVar_add_ae (m := mFs) (memLp_const φ₀) hHy_L2,
    condVar_mul_aestronglyMeasurable_right (mFs := mFs) hφL2 hHy_L2 hys_meas] with _ h1 h2 h3
  rw [hA_eq] at h1
  simp only [Finset.Icc_self, Finset.sum_singleton, principalDet_self, one_pow,
    condVar_const hmFs, condCov_const_left hmFs, Pi.add_apply, Pi.zero_apply, smul_zero,
    zero_add, mul_zero, hfund_eq] at h1 h2 ⊢
  rw [h1, h2, h3]; ring

omit [IsProbabilityMeasure μ] in
/-- $\mu$-almost-everywhere completion of a sub-$\sigma$-algebra `m` inside `mΩ`: a set is
measurable iff it is `mΩ`-measurable and agrees $\mu$-almost everywhere with an `m`-measurable
set. -/
@[instance_reducible]
def aeCompleteSigma (m : MeasurableSpace Ω) (μ : Measure[mΩ] Ω) : MeasurableSpace Ω where
  MeasurableSet' E :=
    MeasurableSet[mΩ] E ∧ ∃ F : Set Ω, MeasurableSet[m] F ∧ (E : Set Ω) =ᵐ[μ] F
  measurableSet_empty :=
    ⟨mΩ.measurableSet_empty, ∅, m.measurableSet_empty, ae_of_all _ fun _ ↦ Iff.rfl⟩
  measurableSet_compl E hE := by
    obtain ⟨hEm, F, hFm, hEF⟩ := hE
    exact ⟨mΩ.measurableSet_compl E hEm, Fᶜ, m.measurableSet_compl F hFm,
      hEF.mono fun _ hω ↦ hω.not⟩
  measurableSet_iUnion f hf := by
    choose F hFm hEF using fun n ↦ (hf n).2
    refine ⟨mΩ.measurableSet_iUnion f fun n ↦ (hf n).1, ⋃ n, F n, m.measurableSet_iUnion F hFm, ?_⟩
    filter_upwards [ae_all_iff.mpr hEF] with ω hω
    simp only [Set.mem_iUnion]
    exact exists_congr hω

omit [IsProbabilityMeasure μ] in
/-- Membership characterization for `aeCompleteSigma`. -/
theorem measurableSet_aeCompleteSigma_iff {m : MeasurableSpace Ω} {E : Set Ω} :
    MeasurableSet[@aeCompleteSigma Ω mΩ m μ] E ↔
      MeasurableSet[mΩ] E ∧ ∃ F : Set Ω, MeasurableSet[m] F ∧ (E : Set Ω) =ᵐ[μ] F :=
  Iff.rfl

omit [IsProbabilityMeasure μ] in
/-- Any sub-$\sigma$-algebra `m ≤ mΩ` is contained in its $\mu$-a.e. completion. -/
theorem le_aeCompleteSigma {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    m ≤ @aeCompleteSigma Ω mΩ m μ :=
  fun E hE ↦ ⟨hm E hE, E, hE, ae_of_all _ fun _ ↦ Iff.rfl⟩

omit [IsProbabilityMeasure μ] in
/-- The $\mu$-a.e. completion of `m` remains a sub-$\sigma$-algebra of `mΩ`. -/
theorem aeCompleteSigma_le (m : MeasurableSpace Ω) :
    @aeCompleteSigma Ω mΩ m μ ≤ mΩ :=
  fun _ hE ↦ hE.1

omit [IsProbabilityMeasure μ] in
/-- Monotonicity of `aeCompleteSigma` in the sub-$\sigma$-algebra. -/
theorem aeCompleteSigma_mono {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) :
    @aeCompleteSigma Ω mΩ m₁ μ ≤ @aeCompleteSigma Ω mΩ m₂ μ :=
  fun _ ⟨hEm, F, hFm, hEF⟩ ↦ ⟨hEm, F, h F hFm, hEF⟩

omit [IsProbabilityMeasure μ] in
/-- An `mΩ`-measurable function agreeing $\mu$-a.e. with an `m`-measurable function is measurable
with respect to `aeCompleteSigma m μ`. -/
theorem measurable_aeCompleteSigma_of_ae_eq {α : Type*} {m : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {f g : Ω → α} (hf : Measurable[mΩ] f) (hg : Measurable[m] g)
    (hfg : f =ᵐ[μ] g) : Measurable[@aeCompleteSigma Ω mΩ m μ] f := fun s hs ↦
  ⟨hf hs, g ⁻¹' s, hg hs, hfg.mono fun _ hω ↦ by simp only [Set.mem_preimage, hω]⟩

omit mΩ μ [IsProbabilityMeasure μ] in
private lemma iInf_negNat_eq {mHist : ℤ → MeasurableSpace Ω} (hmHist_mono : Monotone mHist) :
    (⨅ k : ℕ, mHist (-(k : ℤ))) = ⨅ s : ℤ, mHist s :=
  le_antisymm
    (le_iInf fun s ↦ (iInf_le (fun k : ℕ ↦ mHist (-(k : ℤ))) (-s).toNat).trans
      (hmHist_mono (by omega)))
    (le_iInf fun k ↦ iInf_le mHist (-(k : ℤ)))

/-- Passing from a monotone filtration `mHist` with $\mu$-trivial remote-past tail $\sigma$-algebra
to its $\mu$-a.e. completion preserves $\mu$-triviality of the remote-past tail $\sigma$-algebra. -/
theorem trivial_iInf_aeCompleteSigma {mHist : ℤ → MeasurableSpace Ω}
    (hmHist_mono : Monotone mHist) (hmHist_le : ∀ s : ℤ, mHist s ≤ mΩ)
    (htriv : ∀ E : Set Ω, MeasurableSet[⨅ s : ℤ, mHist s] E → μ E = 0 ∨ μ Eᶜ = 0) :
    ∀ E : Set Ω, MeasurableSet[⨅ s : ℤ, @aeCompleteSigma Ω mΩ (mHist s) μ] E →
      μ E = 0 ∨ μ Eᶜ = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  intro E hE
  have hEmΩ : MeasurableSet[mΩ] E :=
    (iInf_le (fun s : ℤ ↦ @aeCompleteSigma Ω mΩ (mHist s) μ) 0 E hE).1
  let 𝒢 : ℕ → MeasurableSpace Ω := fun n ↦ mHist (-(n : ℤ))
  have h𝒢_anti : Antitone 𝒢 := fun i j hij ↦ hmHist_mono (by omega)
  have h𝒢_le : ∀ n : ℕ, 𝒢 n ≤ mΩ := fun n ↦ hmHist_le (-(n : ℤ))
  have h𝒢_triv : ∀ A : Set Ω, MeasurableSet[⨅ k : ℕ, 𝒢 k] A → μ A = 0 ∨ μ Aᶜ = 0 :=
    iInf_negNat_eq hmHist_mono ▸ htriv
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hEmΩ
  have hce_eq : ∀ n : ℕ, μ[f | 𝒢 n] =ᵐ[μ] f := fun n ↦ by
    obtain ⟨_, F, hFm, hEF⟩ :=
      iInf_le (fun s : ℤ ↦ @aeCompleteSigma Ω mΩ (mHist s) μ) (-(n : ℤ)) E hE
    have hfF : f =ᵐ[μ] F.indicator (fun _ ↦ (1 : ℝ)) := hEF.mono fun ω hω ↦ by
      by_cases h : ω ∈ E
      · simp only [f, Set.indicator_of_mem h, Set.indicator_of_mem (hω.mp h)]
      · simp only [f, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hω.mpr h)]
    exact (condExp_congr_ae hfF).trans <|
      (condExp_of_stronglyMeasurable (h𝒢_le n) (stronglyMeasurable_const.indicator hFm)
        ((integrable_const (1 : ℝ)).indicator (h𝒢_le n F hFm))).eventuallyEq.trans hfF.symm
  have hlim := tendsto_integral_abs_condExp_antitone_of_trivial h𝒢_anti h𝒢_le h𝒢_triv hf_int
  have hconst_lim : Tendsto (fun _ : ℕ ↦ ∫ ω, |f ω - ∫ x, f x ∂μ| ∂μ) atTop (nhds 0) :=
    hlim.congr fun n ↦
      integral_congr_ae ((hce_eq n).mono fun _ hω ↦ congrArg (fun r ↦ |r - ∫ x, f x ∂μ|) hω)
  have hint0 : ∫ ω, |f ω - ∫ x, f x ∂μ| ∂μ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hae0 : (fun ω ↦ |f ω - ∫ x, f x ∂μ|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      ((hf_int.sub (integrable_const _)).abs)).mp hint0
  have hf_ae : ∀ᵐ ω ∂μ, f ω = ∫ x, f x ∂μ := hae0.mono fun ω hω ↦
    sub_eq_zero.mp (abs_eq_zero.mp hω)
  by_cases hp : (∫ x, f x ∂μ) = 1
  · exact Or.inr (measure_mono_null (fun ω (hω : ω ∈ Eᶜ) ↦ by
      change ¬ f ω = ∫ x, f x ∂μ
      simp only [f, Set.indicator_of_notMem hω, hp]
      norm_num) (ae_iff.mp hf_ae))
  · exact Or.inl (measure_mono_null (fun ω (hω : ω ∈ E) ↦ by
      change ¬ f ω = ∫ x, f x ∂μ
      simp only [f, Set.indicator_of_mem hω]
      exact Ne.symm hp) (ae_iff.mp hf_ae))

omit [IsProbabilityMeasure μ] in
private lemma integral_abs_condExp_le {m : MeasurableSpace Ω} {g : Ω → ℝ} (hg : Integrable g μ) :
    ∫ ω, |μ[g | m] ω| ∂μ ≤ ∫ ω, |g ω| ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  have h1 : eLpNorm (μ[g | m]) 1 μ ≤ eLpNorm g 1 μ := eLpNorm_condExp_le_eLpNorm g le_rfl
  have h2 := ENNReal.toReal_mono (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top.ne h1
  rw [eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable] at h2
  simp only [Real.norm_eq_abs] at h2
  exact h2

private lemma tendsto_condExp_L2_atBot
    (mFs mHist : ℤ → MeasurableSpace Ω) (hmHist_mono : Monotone mHist)
    (hmHist_le : ∀ s : ℤ, mHist s ≤ mΩ) (hmFs_le : ∀ s : ℤ, mFs s ≤ mHist s)
    (htriv : ∀ E : Set Ω, MeasurableSet[⨅ s : ℤ, mHist s] E → μ E = 0 ∨ μ Eᶜ = 0)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun s : ℤ ↦ toLpOrZero μ (μ[X | mFs s])) atBot
      (nhds (toLpOrZero μ (fun _ ↦ ∫ ω, X ω ∂μ))) := by
  let _ : MeasurableSpace Ω := mΩ
  let c : ℝ := ∫ ω, X ω ∂μ
  let 𝒢 : ℕ → MeasurableSpace Ω := fun n ↦ mHist (-(n : ℤ))
  have h𝒢_le : ∀ n : ℕ, 𝒢 n ≤ mΩ := fun n ↦ hmHist_le (-(n : ℤ))
  have htriv_ce : μ[X | ⨅ k : ℕ, 𝒢 k] =ᵐ[μ] fun _ ↦ c :=
    condExp_of_trivial_sigma (iInf_le_of_le 0 (h𝒢_le 0))
      (iInf_negNat_eq hmHist_mono ▸ htriv) (hX.integrable one_le_two)
  rw [tendsto_iff_norm_sub_tendsto_zero, tendsto_atBot_iff_nat_sub _ 0 0]
  have hmaj : Tendsto
      (fun n : ℕ ↦ (eLpNorm (μ[X | 𝒢 n] - μ[X | ⨅ k : ℕ, 𝒢 k]) 2 μ).toReal)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_two_condExp_antitone (fun _ _ h ↦ hmHist_mono (by omega)) h𝒢_le hX)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [zero_sub]
  let m := mFs (-(n : ℤ))
  have hm_le_G : m ≤ 𝒢 n := hmFs_le (-(n : ℤ))
  have hm_le_Ω : m ≤ mΩ := hm_le_G.trans (h𝒢_le n)
  have hce_m : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hce_G : MemLp (μ[X | 𝒢 n]) 2 μ := hX.condExp one_le_two
  have hsub_eq : (fun ω ↦ μ[X | m] ω - c) = μ[X | m] - fun _ ↦ c := rfl
  have hdiff_Lp : ‖toLpOrZero μ (μ[X | m]) - toLpOrZero μ (fun _ ↦ c)‖ =
      (eLpNorm (μ[X | m] - fun _ ↦ c) 2 μ).toReal := by
    rw [← toLpOrZero_sub' hce_m (memLp_const c), hsub_eq, Lp.norm_def,
      eLpNorm_congr_ae (coeFn_toLpOrZero_of_memLp (hce_m.sub (memLp_const c)))]
  have hdiff_ae : μ[X | m] - (fun _ ↦ c) =ᵐ[μ] μ[μ[X | 𝒢 n] - (fun _ ↦ c) | m] := by
    have h1 := condExp_condExp_of_le (μ := μ) hm_le_G (h𝒢_le n) (f := X)
    have h2 := condExp_sub (hce_G.integrable one_le_two) (integrable_const c) m
    have h3 : μ[fun _ : Ω ↦ c | m] = fun _ ↦ c := condExp_const hm_le_Ω c
    filter_upwards [h1, h2] with ω h1ω h2ω
    change μ[X | m] ω - c = μ[μ[X | 𝒢 n] - fun _ ↦ c | m] ω
    rw [h2ω, Pi.sub_apply, h1ω, h3]
  have hG_ae : μ[X | 𝒢 n] - (fun _ ↦ c) =ᵐ[μ] μ[X | 𝒢 n] - μ[X | ⨅ k : ℕ, 𝒢 k] :=
    htriv_ce.mono fun ω hω ↦ by simp only [Pi.sub_apply, hω]
  have hle : eLpNorm (μ[X | m] - fun _ ↦ c) 2 μ ≤
      eLpNorm (μ[X | 𝒢 n] - μ[X | ⨅ k : ℕ, 𝒢 k]) 2 μ :=
    (eLpNorm_congr_ae hdiff_ae).le.trans
      ((eLpNorm_condExp_le_eLpNorm _ one_le_two).trans (eLpNorm_congr_ae hG_ae).le)
  rw [hdiff_Lp]
  exact ENNReal.toReal_mono
    (hce_G.sub (hX.condExp (m := ⨅ k : ℕ, 𝒢 k) one_le_two)).eLpNorm_lt_top.ne hle

private lemma tendsto_condExp_and_condVar_atBot
    (mFs mHist : ℤ → MeasurableSpace Ω) (hmHist_mono : Monotone mHist)
    (hmHist_le : ∀ s : ℤ, mHist s ≤ mΩ) (hmFs_le : ∀ s : ℤ, mFs s ≤ mHist s)
    (htriv : ∀ E : Set Ω, MeasurableSet[⨅ s : ℤ, mHist s] E → μ E = 0 ∨ μ Eᶜ = 0)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun s : ℤ ↦ toLpOrZero μ (μ[X | mFs s])) atBot
      (nhds (toLpOrZero μ (fun _ ↦ ∫ ω, X ω ∂μ))) ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, |Var[X; μ | mFs s] ω - Var[X; μ]| ∂μ) atBot (nhds 0) ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, Var[X; μ | mFs s] ω ∂μ) atBot (nhds Var[X; μ]) := by
  let _ : MeasurableSpace Ω := mΩ
  let c : ℝ := ∫ ω, X ω ∂μ
  let 𝒢 : ℕ → MeasurableSpace Ω := fun n ↦ mHist (-(n : ℤ))
  have h𝒢_anti : Antitone 𝒢 := fun _ _ h ↦ hmHist_mono (by omega)
  have h𝒢_le : ∀ n : ℕ, 𝒢 n ≤ mΩ := fun n ↦ hmHist_le (-(n : ℤ))
  have h𝒢_triv : ∀ E : Set Ω, MeasurableSet[⨅ k : ℕ, 𝒢 k] E → μ E = 0 ∨ μ Eᶜ = 0 :=
    iInf_negNat_eq hmHist_mono ▸ htriv
  have hmFs_leΩ : ∀ s : ℤ, mFs s ≤ mΩ := fun s ↦ (hmFs_le s).trans (hmHist_le s)
  have hpred_lim := tendsto_condExp_L2_atBot mFs mHist hmHist_mono hmHist_le hmFs_le htriv hX
  have hcondVar_L1 : Tendsto (fun s : ℤ ↦ ∫ ω, |Var[X; μ | mFs s] ω - Var[X; μ]| ∂μ)
      atBot (nhds 0) := by
    rw [tendsto_atBot_iff_nat_sub _ 0 0]
    let Z : Ω → ℝ := (X - fun _ ↦ c) ^ 2
    have hZ_int : Integrable Z μ := (hX.sub (memLp_const c)).integrable_sq
    have hZ_mean : ∫ ω, Z ω ∂μ = Var[X; μ] := (variance_eq_integral hX.aemeasurable).symm
    have hlim1 : Tendsto (fun n : ℕ ↦ ∫ ω, |μ[Z | 𝒢 n] ω - ∫ x, Z x ∂μ| ∂μ) atTop (nhds 0) :=
      tendsto_integral_abs_condExp_antitone_of_trivial h𝒢_anti h𝒢_le h𝒢_triv hZ_int
    have hlim2 : Tendsto (fun n : ℕ ↦
        ‖toLpOrZero μ (μ[X | mFs (-(n : ℤ))]) - toLpOrZero μ (fun _ ↦ c)‖ ^ 2)
        atTop (nhds 0) := by
      have hsub := (tendsto_atBot_iff_nat_sub _ 0 0).mp
        (tendsto_iff_norm_sub_tendsto_zero.mp hpred_lim)
      simpa only [zero_sub, zero_pow (by norm_num : 2 ≠ 0)] using hsub.pow 2
    have hmaj : Tendsto (fun n : ℕ ↦
        (∫ ω, |μ[Z | 𝒢 n] ω - ∫ x, Z x ∂μ| ∂μ) +
        ‖toLpOrZero μ (μ[X | mFs (-(n : ℤ))]) - toLpOrZero μ (fun _ ↦ c)‖ ^ 2)
        atTop (nhds 0) := by
      simpa only [add_zero] using hlim1.add hlim2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hmaj
    rw [zero_sub]
    let m := mFs (-(n : ℤ))
    have hm_le_G : m ≤ 𝒢 n := hmFs_le (-(n : ℤ))
    have hm_le_Ω : m ≤ mΩ := hmFs_leΩ (-(n : ℤ))
    have hce_m : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
    have hpyth := condExp_sub_sq_ae_eq hm_le_Ω hX (memLp_const c)
      stronglyMeasurable_const.aestronglyMeasurable
    have hpt : ∀ᵐ ω ∂μ, |Var[X; μ | m] ω - Var[X; μ]| ≤
        |μ[Z | m] ω - ∫ x, Z x ∂μ| + (μ[X | m] ω - c) ^ 2 := by
      filter_upwards [hpyth] with ω hω
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply] at hω
      have hvar_eq : Var[X; μ | m] ω - Var[X; μ] =
          (μ[Z | m] ω - ∫ x, Z x ∂μ) - (μ[X | m] ω - c) ^ 2 := by
        rw [hZ_mean]; linarith
      rw [hvar_eq]
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (μ[Z | m] ω - ∫ x, Z x ∂μ), sq_nonneg (μ[X | m] ω - c)],
         by linarith [le_abs_self (μ[Z | m] ω - ∫ x, Z x ∂μ), sq_nonneg (μ[X | m] ω - c)]⟩
    have hbound1 : ∫ ω, |Var[X; μ | m] ω - Var[X; μ]| ∂μ ≤
        (∫ ω, |μ[Z | m] ω - ∫ x, Z x ∂μ| ∂μ) + ∫ ω, (μ[X | m] ω - c) ^ 2 ∂μ := by
      have hi1 : Integrable (fun ω ↦ |μ[Z | m] ω - ∫ x, Z x ∂μ|) μ :=
        (integrable_condExp.sub (integrable_const _)).abs
      have hi2 : Integrable (fun ω ↦ (μ[X | m] ω - c) ^ 2) μ :=
        (hce_m.sub (memLp_const c)).integrable_sq
      rw [← integral_add hi1 hi2]
      exact integral_mono_ae ((integrable_condVar.sub (integrable_const _)).abs) (hi1.add hi2) hpt
    have hterm1 : ∫ ω, |μ[Z | m] ω - ∫ x, Z x ∂μ| ∂μ ≤
        ∫ ω, |μ[Z | 𝒢 n] ω - ∫ x, Z x ∂μ| ∂μ := by
      have hce_diff : (fun ω ↦ μ[Z | m] ω - ∫ x, Z x ∂μ) =ᵐ[μ]
          μ[μ[Z | 𝒢 n] - (fun _ ↦ ∫ x, Z x ∂μ) | m] := by
        have h1 := condExp_condExp_of_le (μ := μ) hm_le_G (h𝒢_le n) (f := Z)
        have h2 := condExp_sub (integrable_condExp (m := 𝒢 n) (f := Z) (μ := μ))
          (integrable_const (μ := μ) (∫ x, Z x ∂μ)) m
        have h3 : μ[fun _ : Ω ↦ ∫ x, Z x ∂μ | m] = fun _ ↦ ∫ x, Z x ∂μ :=
          condExp_const hm_le_Ω (∫ x, Z x ∂μ)
        filter_upwards [h1, h2] with ω h1ω h2ω
        rw [h2ω, Pi.sub_apply, h1ω, h3]
      rw [integral_congr_ae (hce_diff.mono fun _ hω ↦ congrArg abs hω)]
      exact integral_abs_condExp_le (integrable_condExp.sub (integrable_const _))
    have hterm2 : ∫ ω, (μ[X | m] ω - c) ^ 2 ∂μ =
        ‖toLpOrZero μ (μ[X | m]) - toLpOrZero μ (fun _ ↦ c)‖ ^ 2 := by
      rw [← toLpOrZero_sub' hce_m (memLp_const c),
        norm_sq_toLpOrZero_eq_integral_sq (f := fun ω ↦ μ[X | m] ω - c)
          (hce_m.sub (memLp_const c))]
    exact hbound1.trans (add_le_add hterm1 hterm2.le)
  have hmse_lim : Tendsto (fun s : ℤ ↦ ∫ ω, Var[X; μ | mFs s] ω ∂μ) atBot (nhds Var[X; μ]) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hcondVar_L1
    rw [Real.norm_eq_abs, show (∫ ω, Var[X; μ | mFs s] ω ∂μ) - Var[X; μ] =
        ∫ ω, (Var[X; μ | mFs s] ω - Var[X; μ]) ∂μ from by
      rw [integral_sub integrable_condVar (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]]
    exact abs_integral_le_integral_abs
  exact ⟨hpred_lim, hcondVar_L1, hmse_lim⟩

/-- **Remote-past limits (Proposition 10 remarks, lines 1272 and 1289)**: for any observation
sub-$\sigma$-algebra family `mFs` dominated by a monotone past filtration `mHist` whose remote-past
tail $\sigma$-algebra `⨅ s, mHist s` is $\mu$-trivial, as $s \to -\infty$:
1. the optimal predictor $\mathbb{E}[y_t \mid \mathcal{F}_s]$ converges in $L^2(\mu)$ to
   $\mathbb{E}[y_t]$;
2. $\mathbb{E}[y_t]$ agrees with the Proposition 9 series formula;
3. the conditional variance random variable $\mathrm{Var}(y_t \mid \mathcal{F}_s)$ converges in
   $L^1(\mu)$ to the constant $\mathrm{Var}(y_t)$;
4. the expected conditional variance $\mathbb{E}[\mathrm{Var}(y_t \mid \mathcal{F}_s)]$ converges
   to $\mathrm{Var}(y_t)$; and
5. $\mathrm{Var}(y_t)$ agrees with the repaired Proposition 9 variance formula. -/
theorem tendsto_dsar_opt_pred_and_cond_mse_atBot
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℝ}
    (mFs mHist : ℤ → MeasurableSpace Ω) (hmHist_mono : Monotone mHist)
    (hmHist_le : ∀ s : ℤ, mHist s ≤ mΩ) (hmFs_le : ∀ s : ℤ, mFs s ≤ mHist s)
    (htriv : ∀ E : Set Ω, MeasurableSet[⨅ s : ℤ, mHist s] E → μ E = 0 ∨ μ Eᶜ = 0)
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
      (fun ω (r : ℤ) ↦ ε r ω) μ)
    (hL2 : HasL2AbsSummableStochGreen p φ μ)
    (t : ℤ) :
    let y := dsArWoldProcess p φ φ₀ ε μ
    Tendsto (fun s : ℤ ↦ toLpOrZero μ (μ[y t | mFs s])) atBot
      (nhds (toLpOrZero μ (fun _ ↦ ∫ ω, y t ω ∂μ))) ∧
    (∫ ω, y t ω ∂μ =
      φ₀ * ∑' n : ℕ, ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ) ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, |Var[y t; μ | mFs s] ω - Var[y t; μ]| ∂μ) atBot (nhds 0) ∧
    Tendsto (fun s : ℤ ↦ ∫ ω, Var[y t; μ | mFs s] ω ∂μ) atBot (nhds Var[y t; μ]) ∧
    (Var[y t; μ] = φ₀ ^ 2 * Var[(dsArDetUnitLp p φ μ t : Ω → ℝ); μ] +
      σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ) := by
  intro y
  obtain ⟨hpred, hcondVarL1, hmse⟩ := tendsto_condExp_and_condVar_atBot mFs mHist hmHist_mono
    hmHist_le hmFs_le htriv (memLp_dsArWoldProcess p φ φ₀ ε μ t)
  exact ⟨hpred, integral_dsArWoldProcess hξL2 hε hind hL2 φ₀ t, hcondVarL1, hmse,
    prop_dsar_variance hξL2 hε hind hL2 φ₀ t⟩

omit mΩ μ [IsProbabilityMeasure μ] in
/-- Each observed lag $y_{s+1-m}$ ($1 \le m \le p$) is measurable with respect to
`dsarObsSigmaAlgebra`. -/
theorem measurable_obs_y {p : ℕ} {pm : Fin p → ℕ} {y : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {s : ℤ} {m : ℕ} (hm : m ∈ Finset.Icc 1 p) :
    Measurable[dsarObsSigmaAlgebra p pm y φ s] (y (s + 1 - (m : ℤ))) := by
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  let g : Ω → Fin p → ℝ := fun ω k ↦ y (s + 1 - ((k : ℕ) + 1 : ℤ)) ω
  have h : Measurable[MeasurableSpace.comap g inferInstance] (fun ω ↦ g ω ⟨m - 1, by omega⟩) :=
    (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin p)).comp (comap_measurable g)
  have heq : y (s + 1 - (m : ℤ)) = fun ω ↦ g ω ⟨m - 1, by omega⟩ :=
    funext fun ω ↦ congrArg (y · ω) (by dsimp; omega)
  exact heq ▸ h.mono le_sup_left le_rfl

omit mΩ μ [IsProbabilityMeasure μ] in
/-- Each observed coefficient lag $\phi_{m+1, s - l}$ ($0 \le l < p_m$) is measurable with respect
to `dsarObsSigmaAlgebra`. -/
theorem measurable_obs_phi {p : ℕ} {pm : Fin p → ℕ} {y : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    (s : ℤ) (m : Fin p) (l : Fin (pm m)) :
    Measurable[dsarObsSigmaAlgebra p pm y φ s] (φ ((m : ℕ) + 1) (s - (l : ℤ))) := by
  let g : Ω → ∀ k : Fin p, Fin (pm k) → ℝ := fun ω k j ↦ φ ((k : ℕ) + 1) (s - (j : ℤ)) ω
  have h : Measurable[MeasurableSpace.comap g inferInstance] (fun ω ↦ g ω m l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply m).comp (comap_measurable g))
  exact h.mono le_sup_right le_rfl

omit μ [IsProbabilityMeasure μ] in
/-- Sub-$\sigma$-algebra inclusion `dsarObsSigmaAlgebra p pm y φ s ≤ mΩ`. -/
theorem dsarObsSigmaAlgebra_le {p : ℕ} {pm : Fin p → ℕ} {y : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {s : ℤ} (hym : ∀ m ∈ Finset.Icc 1 p, Measurable[mΩ] (y (s + 1 - (m : ℤ))))
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r)) :
    dsarObsSigmaAlgebra p pm y φ s ≤ mΩ :=
  sup_le
    (Measurable.of_eval fun m : Fin p ↦ hym ((m : ℕ) + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).comap_le
    (Measurable.of_eval fun m : Fin p ↦ Measurable.of_eval fun l : Fin (pm m) ↦
      hφm ((m : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (s - (l : ℤ))).comap_le

/-- **Concrete Proposition 10 specialization**: optimal conditional
predictor, forecast error decomposition and unbiasedness, and repaired conditional variance
conditioned on the finite observation $\sigma$-algebra `dsarObsSigmaAlgebra p pm y φ s`. -/
theorem prop_dsar_cond_pred_obs {p : ℕ} (pm : Fin p → ℕ) {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ}
    {ε y : ℤ → Ω → ℝ} {σSq : ℝ} {s t : ℤ} (hst : s < t)
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable[mΩ] (φ m r))
    (hεm : ∀ r : ℤ, Measurable[mΩ] (ε r))
    (hym : ∀ m ∈ Finset.Icc 1 p, Measurable[mΩ] (y (s + 1 - (m : ℤ))))
    (hξL2 : ∀ u v : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u v) 2 μ)
    (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
    (hy : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ)
    (hfund_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s) μ)
    (hHy_L2 : ∀ m ∈ Finset.Icc 1 p,
      MemLp (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) 2 μ)
    (hindFut : Indep (futureEpsSigmaAlgebra ε s)
      (dsarObsSigmaAlgebra p pm y φ s ⊔ coeffSigmaAlgebra p φ) μ) :
    let mKs := dsarObsSigmaAlgebra p pm y φ s
    μ[y t | mKs] =ᵐ[μ] (fun ω ↦
      (∑ m ∈ Finset.Icc 1 p,
        μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mKs] ω * y (s + 1 - (m : ℤ)) ω) +
      φ₀ * ∑ r ∈ Finset.Icc (s + 1) t,
        μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mKs] ω) ∧
    (fun ω ↦ y t ω - μ[y t | mKs] ω) =ᵐ[μ] (fun ω ↦
      φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, (principalDet p (fun j u ↦ φ j u ω) t r -
        μ[fun ω' ↦ principalDet p (fun j u ↦ φ j u ω') t r | mKs] ω)) +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω) t r * ε r ω) +
      (∑ m ∈ Finset.Icc 1 p, (fundamentalSol p (fun j u ↦ φ j u ω) m t s -
        μ[fun ω' ↦ fundamentalSol p (fun j u ↦ φ j u ω') m t s | mKs] ω) *
          y (s + 1 - (m : ℤ)) ω)) ∧
    ∫ ω, (y t ω - μ[y t | mKs] ω) ∂μ = 0 ∧
    Var[y t; μ | mKs] =ᵐ[μ] fun ω ↦
      Var[fun ω' ↦ φ₀ * (∑ r ∈ Finset.Icc (s + 1) t, principalDet p (fun j u ↦ φ j u ω') t r) +
        (∑ m ∈ Finset.Icc 1 p, fundamentalSol p (fun j u ↦ φ j u ω') m t s *
          y (s + 1 - (m : ℤ)) ω'); μ | mKs] ω +
      σSq * ∑ r ∈ Finset.Icc (s + 1) t,
        μ[fun ω' ↦ (principalDet p (fun j u ↦ φ j u ω') t r) ^ 2 | mKs] ω := by
  intro mKs
  have hmKs : mKs ≤ mΩ := dsarObsSigmaAlgebra_le hym hφm
  have hy_meas : ∀ m ∈ Finset.Icc 1 p, AEStronglyMeasurable[mKs] (y (s + 1 - (m : ℤ))) μ :=
    fun m hm ↦ (measurable_obs_y hm).stronglyMeasurable.aestronglyMeasurable
  have hHy_int : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ fundamentalSol p (fun j u ↦ φ j u ω) m t s * y (s + 1 - (m : ℤ)) ω) μ :=
    fun m hm ↦ (hHy_L2 m hm).integrable one_le_two
  obtain ⟨herr, hunb⟩ :=
    prop_dsar_forecast_error hmKs hst hφm hεm hξL2 hε hy hy_meas hfund_int hHy_int hindFut
  exact ⟨prop_dsar_opt_pred hmKs hst hφm hεm hξL2 hε hy hy_meas hfund_int hHy_int hindFut,
    herr, hunb, prop_dsar_cond_variance hmKs hst hφm hεm hξL2 hε hy hy_meas hHy_L2 hindFut⟩

end CondPredProofs
end ConditionalPredictionDSAR

end Papers.arxiv_2110_06168

