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

public import Papers.arxiv_2110_06168.WoldDecomposition
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Double Stochastic Autoregressive Models (DS-AR($p$)): Wold–Cramér and Stationarity

Formalizes the first half of Section 7.4 ("Double Stochastic AR Models") of arXiv:2110.06168v1
(lines 1188–1234): DS-AR($p$) coefficient recurrences (`SolvesDSARCoeffs`) and Green-function
summability conditions (`HasFirstOrderAbsSummableStochGreen`, `HasSecondOrderSummableStochGreen`,
`HasL2AbsSummableStochGreen`, Remark 5), Theorem 8 (`theorem_dsar_wold_repr`,
`theorem_dsar_wold_repr_zero_drift`), and Theorem 9 (`theorem_dsar_stationary_wold_zero_drift`,
`theorem_dsar_stationary_wold`).

## Main declarations (in `Papers.arxiv_2110_06168`)

- `SolvesDSARCoeffs`, `solvesTVARMA_dsar_iff`, `HasFirstOrderAbsSummableStochGreen`,
  `HasSecondOrderSummableStochGreen`, `HasL2AbsSummableStochGreen`,
  `tendsto_integral_sq_principalDet_iff_norm_toLp`,
  `hasL2AbsSummableStochGreen_arOne_of_ae_bound_compl`,
  `hasL2AbsSummableStochGreen_arOne_of_ae_bound`.
- `dsArDetUnitLp`, `dsArDetLp`, `dsArRandLp`, `dsArWoldLp`, `dsArWoldProcess`,
  `summable_dsArRandLp_iff`, `norm_sq_dsArRandLp`, `integral_dsArRandLp_eq_zero`,
  `dsArWoldLp_eq_tsum`, `theorem_dsar_wold_repr`, `theorem_dsar_wold_repr_zero_drift`.
- `IsStrictlyStationaryCoeffs`, `IsStrictlyStationaryPair`, `IsStrictlyStationaryProcess`,
  `integral_principalDet_stationary`, `integral_sq_principalDet_stationary`,
  `hasFirstOrderAbsSummableStochGreen_iff_basepoint`,
  `hasSecondOrderSummableStochGreen_iff_basepoint`, `hasL2AbsSummableStochGreen_iff_basepoint`,
  `isStrictlyStationaryProcess_dsArWoldProcess`, `theorem_dsar_stationary_wold_zero_drift`,
  `theorem_dsar_stationary_wold`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1),
Section 7.4 (`DARcoef`, `2ndORDSUMMABILITY`, Remark 5, Theorem 8 `StoProWoldRepr`, `WoldCramer1`,
Theorem 9 `THEORDSARWC`, lines 1188–1234). Source discrepancies: None in this file (for
Proposition 9 and
Proposition 10 variance cross-covariance repairs, see `DoubleStochasticMoments.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal InnerProductSpace

/-! ### 0. Shared Private Helpers -/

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

private lemma coeFn_finset_sum_Lp' {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω; simpa using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma toLpOrZero_add' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg,
    Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g), coeFn_toLpOrZero_of_memLp hf,
    coeFn_toLpOrZero_of_memLp hg] with _ h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']

private lemma toLpOrZero_sub' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω - g ω) = toLpOrZero μ f - toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω - g ω) 2 μ := hf.sub hg
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg,
    Lp.coeFn_sub (toLpOrZero μ f) (toLpOrZero μ g), coeFn_toLpOrZero_of_memLp hf,
    coeFn_toLpOrZero_of_memLp hg] with _ h1 hs hf' hg'
  rw [h1, hs, Pi.sub_apply, hf', hg']

private lemma toLpOrZero_smul' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    toLpOrZero μ (fun ω ↦ c * f ω) = c • toLpOrZero μ f := Lp.ext <| by
  filter_upwards [coeFn_toLpOrZero_of_memLp (hf.const_mul c), Lp.coeFn_smul c (toLpOrZero μ f),
    coeFn_toLpOrZero_of_memLp hf] with _ h1 h2 h3; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma memLp_fun_finsetSum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  convert memLp_finsetSum' s hf using 1; ext ω; simp only [Finset.sum_apply]

private lemma toLpOrZero_finset_sum' {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    toLpOrZero μ (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, toLpOrZero μ (f i) := by
  classical
  refine Lp.ext ?_
  have hall := (ae_ball_iff (Finset.countable_toSet s)).mpr fun i hi ↦
    coeFn_toLpOrZero_of_memLp (hf i hi)
  filter_upwards [coeFn_toLpOrZero_of_memLp (memLp_fun_finsetSum s f hf),
    coeFn_finset_sum_Lp' s (fun i ↦ toLpOrZero μ (f i)), hall] with _ hm hs ha
  rw [hm, hs]; exact (Finset.sum_congr rfl fun i hi ↦ ha i hi).symm

private lemma integral_abs_mul_le_norm_mul_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤ ‖toLpOrZero μ f‖ * ‖toLpOrZero μ g‖ := by
  have hfa : MemLp (fun ω ↦ |f ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have hga : MemLp (fun ω ↦ |g ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hg.norm
  have hna : ∀ {h : Ω → ℝ} (hh : MemLp h 2 μ) (hha : MemLp (fun ω ↦ |h ω|) 2 μ),
      ‖toLpOrZero μ (fun ω ↦ |h ω|)‖ = ‖toLpOrZero μ h‖ := fun hh hha ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_toLpOrZero_eq_integral_sq hha, norm_sq_toLpOrZero_eq_integral_sq hh]
      simp only [sq_abs]
  rw [← inner_toLpOrZero_eq_integral hfa hga, ← hna hf hfa, ← hna hg hga]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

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

private lemma summable_add_iff_of_orthogonal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ι → E} (horth : ∀ i j, ⟪a i, b j⟫_ℝ = 0) :
    Summable (fun i ↦ a i + b i) ↔ Summable a ∧ Summable b := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ ha.add hb⟩
  have hpyth : ∀ s : Finset ι, ‖∑ i ∈ s, (a i + b i)‖ ^ 2 =
      ‖∑ i ∈ s, a i‖ ^ 2 + ‖∑ i ∈ s, b i‖ ^ 2 := fun s ↦ by
    have h0 : ⟪∑ i ∈ s, a i, ∑ j ∈ s, b j⟫_ℝ = 0 := by
      rw [sum_inner]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_sum]; exact Finset.sum_eq_zero fun j _ ↦ horth i j
    rw [Finset.sum_add_distrib, norm_add_sq_real, h0, mul_zero, add_zero]
  have hvan := summable_iff_vanishing_norm.mp hab
  refine ⟨summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_,
    summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hvan ε hε
    refine ⟨t, fun s hd ↦ ?_⟩
    have hle : ‖∑ i ∈ s, a i‖ ≤ ‖∑ i ∈ s, (a i + b i)‖ := by
      nlinarith [hpyth s, norm_nonneg (∑ i ∈ s, a i), norm_nonneg (∑ i ∈ s, (a i + b i)),
        sq_nonneg (‖∑ i ∈ s, b i‖)]
    exact hle.trans_lt (ht s hd)
  · obtain ⟨t, ht⟩ := hvan ε hε
    refine ⟨t, fun s hd ↦ ?_⟩
    have hle : ‖∑ i ∈ s, b i‖ ≤ ‖∑ i ∈ s, (a i + b i)‖ := by
      nlinarith [hpyth s, norm_nonneg (∑ i ∈ s, b i), norm_nonneg (∑ i ∈ s, (a i + b i)),
        sq_nonneg (‖∑ i ∈ s, a i‖)]
    exact hle.trans_lt (ht s hd)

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

private def piToArCoeff (p : ℕ) (g : Fin p → ℤ → ℝ) (m : ℕ) (r : ℤ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ p then g ⟨m - 1, by omega⟩ r else 0

private lemma measurable_principalDet_pi (p : ℕ) (t s : ℤ) :
    Measurable (fun g : Fin p → ℤ → ℝ ↦ principalDet p (piToArCoeff p g) t s) :=
  measurable_principalDet_of_mem fun m hm r _ ↦ by
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    have hfun : (fun g : Fin p → ℤ → ℝ ↦ piToArCoeff p g m r) =
        fun g ↦ g ⟨m - 1, by omega⟩ r := by
      ext g; simp [piToArCoeff, hm1, hmp]
    rw [hfun]
    exact (measurable_pi_apply r).comp (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin p))

private lemma principalDet_piToArCoeff_eq {Ω : Type*} (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ)
    (t s : ℤ) (ω : Ω) :
    principalDet p (piToArCoeff p (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)) t s =
      principalDet p (fun m r ↦ φ m r ω) t s := by
  refine principalDet_congr fun m hm _ _ ↦ ?_; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  simp only [piToArCoeff, hm1, hmp, and_self, ↓reduceDIte]
  exact congrArg₂ (φ · · ω) (by omega) rfl

end Helpers

/-! ### 1. DS-AR($p$) Model Equations, Summability Conditions, and Remark 5 -/

section ModelAndSummability
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Double Stochastic AR($p$) coefficient recurrence (eq. `DARcoef`, Section 7.4). -/
def SolvesDSARCoeffs (p : ℕ) (pm : Fin p → ℕ) (β₀ : Fin p → ℝ) (β : Fin p → ℕ → ℝ)
    (e : Fin p → ℤ → Ω → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ m : Fin p, ∀ t : ℤ, φ ((m : ℕ) + 1) t =ᵐ[μ] fun ω ↦
    β₀ m + (∑ l ∈ Finset.Icc 1 (pm m), β m l * φ ((m : ℕ) + 1) (t - (l : ℤ)) ω) + e m t ω

@[grind =] theorem solvesDSARCoeffs_iff {p : ℕ} {pm : Fin p → ℕ} {β₀ : Fin p → ℝ}
    {β : Fin p → ℕ → ℝ} {e : Fin p → ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω} :
    SolvesDSARCoeffs p pm β₀ β e φ μ ↔ ∀ m : Fin p, ∀ t : ℤ, φ ((m : ℕ) + 1) t =ᵐ[μ] fun ω ↦
      β₀ m + (∑ l ∈ Finset.Icc 1 (pm m), β m l * φ ((m : ℕ) + 1) (t - (l : ℤ)) ω) + e m t ω :=
  Iff.rfl

/-- Constant-drift pure AR($p$) specialization of `SolvesTVARMA` (eq. `STVAR`). -/
theorem solvesTVARMA_dsar_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φ₀ : ℝ} {ε y : ℤ → Ω → ℝ}
    {μ : Measure Ω} : SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε y μ ↔
      ∀ t : ℤ, y t =ᵐ[μ] fun ω ↦
        φ₀ + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - (m : ℤ)) ω) + ε t ω := by
  simp [solvesTVARMA_iff, maProcessStoch_apply]

/-- First-order absolute summability: each $\xi(t, t - n)$ is integrable and
$\sum_{n=0}^{\infty} |\mathbb{E}[\xi(t, t - n)]| < \infty$. -/
def HasFirstOrderAbsSummableStochGreen (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, ∀ n : ℕ, Integrable (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) μ) ∧
  (∀ t : ℤ, Summable (fun n : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ|))

@[grind =] theorem hasFirstOrderAbsSummableStochGreen_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} : HasFirstOrderAbsSummableStochGreen p φ μ ↔
      (∀ t : ℤ, ∀ n : ℕ,
        Integrable (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) μ) ∧
      (∀ t : ℤ, Summable
        (fun n : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ|)) := Iff.rfl

/-- Integrability of $\xi(t, t - n)$ from `HasFirstOrderAbsSummableStochGreen`. -/
theorem HasFirstOrderAbsSummableStochGreen.integrable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasFirstOrderAbsSummableStochGreen p φ μ) (t : ℤ) (n : ℕ) :
    Integrable (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) μ := h.1 t n

/-- Integrability of $\xi(t, s)$ for all $t, s \in \mathbb{Z}$ from
`HasFirstOrderAbsSummableStochGreen`. -/
theorem HasFirstOrderAbsSummableStochGreen.integrable_all {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} (h : HasFirstOrderAbsSummableStochGreen p φ μ) (t s : ℤ) :
    Integrable (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) μ := by
  by_cases hlt : t < s
  · simp only [principalDet_of_lt _ _ hlt]; exact integrable_fun_zero _ _ _
  · have hEq : t - ((t - s).toNat : ℤ) = s := by omega
    simpa only [hEq] using h.1 t (t - s).toNat

/-- Summability of $|\mathbb{E}[\xi(t, t - n)]|$ from `HasFirstOrderAbsSummableStochGreen`. -/
theorem HasFirstOrderAbsSummableStochGreen.summable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasFirstOrderAbsSummableStochGreen p φ μ) (t : ℤ) :
    Summable (fun n : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ|) := h.2 t

/-- Second-order summability: each $\xi(t, t - n) \in L^2(\mu)$ and
$\sum_{n=0}^{\infty} \mathbb{E}[\xi^2(t, t - n)] < \infty$. -/
def HasSecondOrderSummableStochGreen (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, ∀ n : ℕ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ) ∧
  (∀ t : ℤ, Summable (fun n : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ))

@[grind =] theorem hasSecondOrderSummableStochGreen_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} : HasSecondOrderSummableStochGreen p φ μ ↔
      (∀ t : ℤ, ∀ n : ℕ,
        MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ) ∧
      (∀ t : ℤ, Summable
        (fun n : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ)) := Iff.rfl

/-- $L^2(\mu)$ membership of $\xi(t, t - n)$ from `HasSecondOrderSummableStochGreen`. -/
theorem HasSecondOrderSummableStochGreen.memLp {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) (n : ℕ) :
    MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ := h.1 t n

/-- $L^2(\mu)$ membership of $\xi(t, s)$ for all $t, s \in \mathbb{Z}$ from
`HasSecondOrderSummableStochGreen`. -/
theorem HasSecondOrderSummableStochGreen.memLp_all {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasSecondOrderSummableStochGreen p φ μ) (t s : ℤ) :
    MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ := by
  by_cases hlt : t < s
  · simp only [principalDet_of_lt _ _ hlt]; exact MemLp.zero'
  · have hEq : t - ((t - s).toNat : ℤ) = s := by omega
    simpa only [hEq] using h.1 t (t - s).toNat

/-- Summability of $\mathbb{E}[\xi^2(t, t - n)]$ from `HasSecondOrderSummableStochGreen`. -/
theorem HasSecondOrderSummableStochGreen.summable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    Summable (fun n : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ) :=
  h.2 t

/-- $L^2$-norm summability: each $\xi(t, t - n) \in L^2(\mu)$ and
$\sum_{n=0}^{\infty} \|\xi(t, t - n)\|_{L^2(\mu)} < \infty$. -/
def HasL2AbsSummableStochGreen (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, ∀ n : ℕ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ) ∧
  (∀ t : ℤ, Summable
    (fun n : ℕ ↦ ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))‖))

@[grind =] theorem hasL2AbsSummableStochGreen_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω} :
    HasL2AbsSummableStochGreen p φ μ ↔
      (∀ t : ℤ, ∀ n : ℕ,
        MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ) ∧
      (∀ t : ℤ, Summable
        (fun n : ℕ ↦ ‖toLpOrZero μ
          (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))‖)) :=
  Iff.rfl

/-- $L^2(\mu)$ membership of $\xi(t, t - n)$ from `HasL2AbsSummableStochGreen`. -/
theorem HasL2AbsSummableStochGreen.memLp {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasL2AbsSummableStochGreen p φ μ) (t : ℤ) (n : ℕ) :
    MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) 2 μ := h.1 t n

/-- $L^2(\mu)$ membership of $\xi(t, s)$ for all $t, s \in \mathbb{Z}$ from
`HasL2AbsSummableStochGreen`. -/
theorem HasL2AbsSummableStochGreen.memLp_all {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasL2AbsSummableStochGreen p φ μ) (t s : ℤ) :
    MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ := by
  by_cases hlt : t < s
  · simp only [principalDet_of_lt _ _ hlt]; exact MemLp.zero'
  · have hEq : t - ((t - s).toNat : ℤ) = s := by omega
    simpa only [hEq] using h.1 t (t - s).toNat

/-- Summability of $\|\xi(t, t - n)\|_{L^2(\mu)}$ from `HasL2AbsSummableStochGreen`. -/
theorem HasL2AbsSummableStochGreen.summable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (h : HasL2AbsSummableStochGreen p φ μ) (t : ℤ) :
    Summable
      (fun n : ℕ ↦ ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))‖) :=
  h.2 t

/-- $L^2$-norm summability implies first-order absolute summability on a probability space. -/
theorem HasL2AbsSummableStochGreen.hasFirstOrderAbsSummable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : HasL2AbsSummableStochGreen p φ μ) : HasFirstOrderAbsSummableStochGreen p φ μ :=
  ⟨fun t n ↦ (h.1 t n).integrable one_le_two, fun t ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
      have hEq : ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) ∂μ =
          ⟪toLpOrZero μ (fun _ ↦ (1 : ℝ)),
            toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))⟫_ℝ := by
        rw [inner_const_one_Lp]
        exact (integral_congr_ae (coeFn_toLpOrZero_of_memLp (h.1 t n))).symm
      rw [hEq]; exact (abs_real_inner_le_norm _ _).trans (by rw [norm_toLpOrZero_one, one_mul]))
      (h.2 t)⟩

/-- $L^2$-norm summability implies second-order summability. -/
theorem HasL2AbsSummableStochGreen.hasSecondOrderSummable {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} (h : HasL2AbsSummableStochGreen p φ μ) :
    HasSecondOrderSummableStochGreen p φ μ :=
  ⟨h.1, fun t ↦
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right ((h.2 t).le_tsum n fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _))
      ((h.2 t).mul_left _)).congr fun n ↦ norm_sq_toLpOrZero_eq_integral_sq (h.1 t n)⟩

/-- Necessary condition for first-order absolute summability: $\mathbb{E}[\xi(t, s)] \to 0$. -/
theorem HasFirstOrderAbsSummableStochGreen.tendsto_atBot_zero {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} (h : HasFirstOrderAbsSummableStochGreen p φ μ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ ∫ ω, principalDet p (fun m r ↦ φ m r ω) t s ∂μ) atBot (nhds 0) :=
  (tendsto_atBot_iff_nat_sub _ t 0).mpr (h.2 t).of_abs.tendsto_atTop_zero

/-- Necessary condition for second-order summability: $\mathbb{E}[\xi^2(t, s)] \to 0$. -/
theorem HasSecondOrderSummableStochGreen.tendsto_atBot_zero {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    {μ : Measure Ω} (h : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) atBot (nhds 0) :=
  (tendsto_atBot_iff_nat_sub _ t 0).mpr (h.2 t).tendsto_atTop_zero

/-- Equivalence between $\mathbb{E}[\xi^2(t, s)] \to 0$ and $\|\xi(t, s)\|_{L^2} \to 0$
(Section 7.4 remark, lines 1259–1262). -/
theorem tendsto_integral_sq_principalDet_iff_norm_toLp {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) atBot (nhds 0) ↔
      Tendsto (fun s : ℤ ↦ ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s)‖)
        atBot (nhds 0) := by
  rw [show (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) = fun s : ℤ ↦
      ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s)‖ ^ 2
    from funext fun s ↦ (norm_sq_toLpOrZero_eq_integral_sq (hξL2 t s)).symm]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h.pow 2⟩
  have h0 : Tendsto (fun s : ℤ ↦
      Real.sqrt (‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s)‖ ^ 2))
      atBot (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
  exact h0.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Remark 5 sufficient condition (AR(1) with finitely many exceptions)**: if
$|\phi_{1r}| \le \rho < 1$ a.s. outside a finite set $S$ and $|\phi_{1r}| \le C$ a.s. on $S$, then
every $\xi(t, s) \in L^2(\mu)$ and `HasL2AbsSummableStochGreen` holds. -/
theorem hasL2AbsSummableStochGreen_arOne_of_ae_bound_compl {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ρ C : ℝ} {S : Finset ℤ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmeas : ∀ r : ℤ, AEStronglyMeasurable (φ 1 r) μ)
    (hcompl : ∀ r : ℤ, r ∉ S → ∀ᵐ ω ∂μ, |φ 1 r ω| ≤ ρ)
    (hS : ∀ r ∈ S, ∀ᵐ ω ∂μ, |φ 1 r ω| ≤ C) :
    (∀ t s : ℤ, MemLp (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) t s) 2 μ) ∧
      HasL2AbsSummableStochGreen 1 φ μ := by
  classical
  let K : ℝ := max 1 C
  have hK1 : 1 ≤ K := le_max_left 1 C
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hbound : ∀ t s : ℤ, s ≤ t → ∀ᵐ ω ∂μ, |principalDet 1 (fun m r ↦ φ m r ω) t s| ≤
      K ^ S.card * ρ ^ ((t - s).toNat - S.card) := fun t s hst ↦ by
    let I := Finset.Icc (s + 1) t
    have hall : ∀ᵐ ω ∂μ, ∀ r ∈ I, (r ∉ S → |φ 1 r ω| ≤ ρ) ∧ (r ∈ S → |φ 1 r ω| ≤ K) :=
      (ae_ball_iff (Finset.countable_toSet I)).mpr fun r _ ↦ by
        by_cases hrS : r ∈ S
        · exact (hS r hrS).mono fun _ hω ↦
            ⟨fun h ↦ False.elim (h hrS), fun _ ↦ hω.trans (le_max_right 1 C)⟩
        · exact (hcompl r hrS).mono fun _ hω ↦ ⟨fun _ ↦ hω, fun h ↦ False.elim (hrS h)⟩
    filter_upwards [hall] with ω hω
    rw [principalDet_arOne (fun m r ↦ φ m r ω) hst, Finset.abs_prod,
      ← Finset.prod_filter_mul_prod_filter_not I (· ∈ S)]
    have hc1 : (I.filter (· ∈ S)).card ≤ S.card :=
      Finset.card_le_card fun _ hr ↦ (Finset.mem_filter.mp hr).2
    have hIcard : I.card = (t - s).toNat := by dsimp [I]; rw [Int.card_Icc]; omega
    have hadd := Finset.card_filter_add_card_filter_not (s := I) (p := (· ∈ S))
    exact mul_le_mul (((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦
          (hω r (Finset.mem_filter.mp hr).1).2 (Finset.mem_filter.mp hr).2).trans_eq
        (Finset.prod_const K)).trans (pow_le_pow_right₀ hK1 hc1))
      (((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦
          (hω r (Finset.mem_filter.mp hr).1).1 (Finset.mem_filter.mp hr).2).trans_eq
        (Finset.prod_const ρ)).trans (pow_le_pow_of_le_one hρ0 hρ1.le (by omega)))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hK0 _)
  have hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) t s) 2 μ :=
    fun t s ↦ by
      by_cases hlt : t < s
      · simp only [principalDet_of_lt _ _ hlt]; exact memLp_const 0
      · have hst := not_lt.mp hlt
        have hm_ae : AEStronglyMeasurable
            (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) t s) μ := by
          simp_rw [principalDet_arOne _ hst]
          exact Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ hmeas r
        exact MemLp.of_bound hm_ae (K ^ S.card * ρ ^ ((t - s).toNat - S.card))
          ((hbound t s hst).mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hg : Summable (fun n : ℕ ↦ K ^ S.card * ρ ^ (n - S.card)) := by
    rw [← summable_nat_add_iff S.card]
    simpa only [Nat.add_sub_cancel] using
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left (K ^ S.card)
  refine ⟨hξL2, fun t n ↦ hξL2 t (t - (n : ℤ)),
    fun t ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg⟩
  have hint : ∫ ω, (principalDet 1 (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ ≤
      (K ^ S.card * ρ ^ (n - S.card)) ^ 2 :=
    (integral_mono_ae (hξL2 t (t - (n : ℤ))).integrable_sq
      (integrable_const ((K ^ S.card * ρ ^ (n - S.card)) ^ 2))
      ((hbound t (t - (n : ℤ)) (by omega)).mono fun ω hω ↦ by
        dsimp only
        rw [← sq_abs]
        rw [show (t - (t - (n : ℤ))).toNat = n by omega] at hω
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)).trans_eq (by simp)
  have hnr := Real.sqrt_le_sqrt hint
  rwa [← norm_sq_toLpOrZero_eq_integral_sq (hξL2 t (t - (n : ℤ))), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (pow_nonneg hK0 _) (pow_nonneg hρ0 _))] at hnr

/-- Uniform AR(1) specialization of Remark 5 (`S = ∅`). -/
theorem hasL2AbsSummableStochGreen_arOne_of_ae_bound {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmeas : ∀ r : ℤ, AEStronglyMeasurable (φ 1 r) μ) (hbound : ∀ r : ℤ, ∀ᵐ ω ∂μ, |φ 1 r ω| ≤ ρ) :
    (∀ t s : ℤ, MemLp (fun ω ↦ principalDet 1 (fun m r ↦ φ m r ω) t s) 2 μ) ∧
      HasL2AbsSummableStochGreen 1 φ μ :=
  hasL2AbsSummableStochGreen_arOne_of_ae_bound_compl (S := ∅) (C := ρ) hρ0 hρ1 hmeas
    (fun r _ ↦ hbound r) (fun _ hr ↦ False.elim (Finset.notMem_empty _ hr))

end ModelAndSummability

/-! ### 2. Theorem 8: Stochastic Wold–Cramér Decomposition in $L^2(\mu)$ -/

section WoldCramerDSAR
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unit-drift stochastic Green-function sum $\sum_{n=0}^{\infty} \xi(t, t - n)$ in `Lp ℝ 2 μ`. -/
noncomputable def dsArDetUnitLp (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) (t : ℤ) : Lp ℝ 2 μ :=
  ∑' n : ℕ, toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))

theorem dsArDetUnitLp_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) (t : ℤ) :
    dsArDetUnitLp p φ μ t =
      ∑' n : ℕ, toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) := rfl

/-- Drift component $\sum_{n=0}^{\infty} \phi_0\,\xi(t, t - n)$ in `Lp ℝ 2 μ`. -/
noncomputable def dsArDetLp (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (μ : Measure Ω) (t : ℤ) :
    Lp ℝ 2 μ :=
  ∑' n : ℕ, φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))

@[simp, grind =] theorem dsArDetLp_zero_drift (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) (t : ℤ) :
    dsArDetLp p φ 0 μ t = 0 := by simp [dsArDetLp]

/-- Factoring scalar drift out of `dsArDetLp`. -/
theorem dsArDetLp_eq_smul {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω} {t : ℤ}
    (hsum : Summable
      (fun n : ℕ ↦ toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))))
    (φ₀ : ℝ) : dsArDetLp p φ φ₀ μ t = φ₀ • dsArDetUnitLp p φ μ t :=
  (hsum.hasSum.const_smul φ₀).tsum_eq

/-- Innovation component $\sum_{n=0}^{\infty} \xi(t, t - n)\,\varepsilon_{t - n}$ in `Lp ℝ 2 μ`. -/
noncomputable def dsArRandLp (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω)
    (t : ℤ) : Lp ℝ 2 μ :=
  ∑' n : ℕ, toLpOrZero μ
    (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω)

theorem dsArRandLp_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (t : ℤ) :
    dsArRandLp p φ ε μ t = ∑' n : ℕ, toLpOrZero μ
      (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω) := rfl

/-- Full DS-AR($p$) Wold–Cramér element in `Lp ℝ 2 μ`. -/
noncomputable def dsArWoldLp (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) : Lp ℝ 2 μ :=
  dsArDetLp p φ φ₀ μ t + dsArRandLp p φ ε μ t

theorem dsArWoldLp_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) :
    dsArWoldLp p φ φ₀ ε μ t = dsArDetLp p φ φ₀ μ t + dsArRandLp p φ ε μ t := rfl

/-- Canonical real-valued DS-AR($p$) Wold–Cramér stochastic process (eq. `WoldCramer1`). -/
noncomputable def dsArWoldProcess (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) (ω : Ω) : ℝ :=
  (dsArWoldLp p φ φ₀ ε μ t : Ω → ℝ) ω

theorem dsArWoldProcess_eq (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) :
    dsArWoldProcess p φ φ₀ ε μ t = (dsArWoldLp p φ φ₀ ε μ t : Ω → ℝ) := rfl

/-- $L^2(\mu)$ membership of `dsArWoldProcess`. -/
theorem memLp_dsArWoldProcess (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) : MemLp (dsArWoldProcess p φ φ₀ ε μ t) 2 μ := Lp.memLp _

/-- Projection of `dsArWoldProcess` back into `Lp ℝ 2 μ`. -/
theorem toLpOrZero_dsArWoldProcess (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φ₀ : ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) :
    toLpOrZero μ (dsArWoldProcess p φ φ₀ ε μ t) = dsArWoldLp p φ φ₀ ε μ t := by
  rw [toLpOrZero_of_memLp (memLp_dsArWoldProcess p φ φ₀ ε μ t)]; exact Lp.ext (MemLp.coeFn_toLp _)

private lemma summable_det_of_L2 {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    Summable (fun n : ℕ ↦
      φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))) :=
  Summable.of_norm_bounded (g := fun n ↦ |φ₀| * ‖toLpOrZero μ
    (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))‖)
    ((hL2.2 t).mul_left |φ₀|) fun _ ↦ by rw [norm_smul, Real.norm_eq_abs]

private lemma indepFun_principalDet_eps {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
    {μ : Measure Ω} (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
      (fun ω (r : ℤ) ↦ ε r ω) μ) (t s u : ℤ) :
    IndepFun (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) (ε u) μ := by
  have hc := hind.comp (measurable_principalDet_pi p t s) (measurable_pi_apply u)
  exact hc.congr (ae_of_all _ fun ω ↦ principalDet_piToArCoeff_eq p φ t s ω) EventuallyEq.rfl

private lemma indepFun_principalDet_mul_eps_mul {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
    {μ : Measure Ω} (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
      (fun ω (r : ℤ) ↦ ε r ω) μ) (t₁ s₁ t₂ s₂ u₁ u₂ : ℤ) :
    IndepFun (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t₁ s₁ *
        principalDet p (fun m r ↦ φ m r ω) t₂ s₂) (fun ω ↦ ε u₁ ω * ε u₂ ω) μ := by
  have hc := hind.comp
    ((measurable_principalDet_pi p t₁ s₁).mul (measurable_principalDet_pi p t₂ s₂))
    ((measurable_pi_apply u₁).mul (measurable_pi_apply u₂))
  exact hc.congr (ae_of_all _ fun ω ↦ by
      simp only [Function.comp_apply, Pi.mul_apply, principalDet_piToArCoeff_eq])
    EventuallyEq.rfl

section WoldCramerDSARProofs
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
  {σSq : ℝ}
  (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
  (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
  (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
    (fun ω (r : ℤ) ↦ ε r ω) μ)
include hξL2 hε hind

omit [IsProbabilityMeasure μ] in
/-- Independence ensures $\xi(t, s)\,\varepsilon_u \in L^2(\mu)$ when $\xi(t, s), \varepsilon_u
\in L^2(\mu)$. -/
theorem memLp_principalDet_mul_eps (t s u : ℤ) :
    MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s * ε u ω) 2 μ := by
  have hi2 := (indepFun_principalDet_eps hind t s u).comp (measurable_id.pow_const 2)
    (measurable_id.pow_const 2)
  refine (memLp_two_iff_integrable_sq
    ((hξL2 t s).aestronglyMeasurable.mul (hε.memLp u).aestronglyMeasurable)).mpr ?_
  convert hi2.integrable_mul (hξL2 t s).integrable_sq (hε.memLp u).integrable_sq using 1
  ext ω; simp only [Function.comp_apply, Pi.mul_apply, id_eq]; ring

omit [IsProbabilityMeasure μ] in
private lemma memLp_dsar_term (φ₀ : ℝ) (t r : ℤ) :
    MemLp (fun ω ↦ principalDet p (fun m u ↦ φ m u ω) t r * (φ₀ + ε r ω)) 2 μ := by
  convert ((hξL2 t r).const_mul φ₀).add (memLp_principalDet_mul_eps hξL2 hε hind t r r) using 1
  ext ω; simp only [Pi.add_apply]; ring

/-- Pairwise orthogonality and squared $L^2$ norms of the DS-AR($p$) innovation terms. -/
theorem inner_principalDet_mul_eps (t : ℤ) (n k : ℕ) :
    ⟪toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        ε (t - (n : ℤ)) ω),
      toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) *
        ε (t - (k : ℤ)) ω)⟫_ℝ =
      if n = k then σSq * ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ
      else 0 := by
  rw [inner_toLpOrZero_eq_integral (memLp_principalDet_mul_eps hξL2 hε hind t _ _)
    (memLp_principalDet_mul_eps hξL2 hε hind t _ _),
    show (fun ω ↦ (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω) *
        (principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) * ε (t - (k : ℤ)) ω)) = fun ω ↦
        (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) *
          (ε (t - (n : ℤ)) ω * ε (t - (k : ℤ)) ω) from funext fun _ ↦ by ring,
    (indepFun_principalDet_mul_eps_mul hind t _ t _ _ _).integral_fun_mul_eq_mul_integral
      ((hξL2 t _).aestronglyMeasurable.mul (hξL2 t _).aestronglyMeasurable)
      ((hε.memLp _).aestronglyMeasurable.mul (hε.memLp _).aestronglyMeasurable)]
  split_ifs with hnk
  · subst hnk
    rw [show ∫ ω, ε (t - (n : ℤ)) ω * ε (t - (n : ℤ)) ω ∂μ = σSq from by
        simpa only [sq] using hε.integral_sq_eq (t - (n : ℤ)), mul_comm]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm)
  · rw [hε.integral_mul_eq_zero (show t - (n : ℤ) ≠ t - (k : ℤ) by omega), mul_zero]

omit [IsProbabilityMeasure μ] in
/-- Orthogonality in $L^2(\mu)$ between drift terms $\xi(t, t - n)$ and innovation terms. -/
theorem inner_principalDet_principalDet_mul_eps (t : ℤ) (n k : ℕ) :
    ⟪toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))),
      toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) *
        ε (t - (k : ℤ)) ω)⟫_ℝ = 0 := by
  rw [inner_toLpOrZero_eq_integral (hξL2 t _) (memLp_principalDet_mul_eps hξL2 hε hind t _ _)]
  have hind' : IndepFun (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) (ε (t - (k : ℤ))) μ := by
    have hc := hind.comp
      ((measurable_principalDet_pi p t (t - (n : ℤ))).mul
        (measurable_principalDet_pi p t (t - (k : ℤ))))
      (measurable_pi_apply (t - (k : ℤ)))
    exact hc.congr (ae_of_all _ fun ω ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, principalDet_piToArCoeff_eq])
      EventuallyEq.rfl
  rw [show (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) * ε (t - (k : ℤ)) ω)) = fun ω ↦
        (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) * ε (t - (k : ℤ)) ω
      from funext fun _ ↦ by ring,
    hind'.integral_fun_mul_eq_mul_integral
      ((hξL2 t _).aestronglyMeasurable.mul (hξL2 t _).aestronglyMeasurable)
      (hε.memLp _).aestronglyMeasurable, hε.integral_eq_zero, mul_zero]

private lemma dsArRand_orth_and_norm (t : ℤ) :
    (∀ i j : ℕ, i ≠ j →
      ⟪toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (i : ℤ)) *
          ε (t - (i : ℤ)) ω),
        toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (j : ℤ)) *
          ε (t - (j : ℤ)) ω)⟫_ℝ = 0) ∧
    (∀ n : ℕ, ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        ε (t - (n : ℤ)) ω)‖ ^ 2 =
      σSq * ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ) :=
  ⟨fun i j hij ↦ by
      rw [inner_principalDet_mul_eps hξL2 hε hind t i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij],
    fun n ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_principalDet_mul_eps hξL2 hε hind t n n]
      simp only [↓reduceIte]⟩

/-- Exact $L^2(\mu)$ convergence equivalence for the DS-AR($p$) innovation series. -/
theorem summable_dsArRandLp_iff (t : ℤ) :
    Summable (fun n : ℕ ↦ toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω)) ↔
      Summable (fun n : ℕ ↦
        ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ) := by
  obtain ⟨horth, hnorm⟩ := dsArRand_orth_and_norm hξL2 hε hind t
  rw [summable_iff_summable_norm_sq_of_orthogonal horth, funext hnorm]
  exact ⟨fun h ↦ by simpa only [inv_mul_cancel_left₀ (hε.sigmaSq_pos 0).ne'] using h.mul_left σSq⁻¹,
    fun h ↦ h.mul_left σSq⟩

/-- Squared $L^2$ norm of `dsArRandLp` under second-order summability. -/
theorem norm_sq_dsArRandLp (hsq : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    ‖dsArRandLp p φ ε μ t‖ ^ 2 =
      σSq * ∑' n : ℕ, ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ := by
  obtain ⟨horth, hnorm⟩ := dsArRand_orth_and_norm hξL2 hε hind t
  rw [dsArRandLp, norm_sq_tsum_of_orthogonal horth ((funext hnorm) ▸ (hsq.2 t).mul_left σSq),
    funext hnorm, tsum_mul_left]

/-- Mean-zero property of the DS-AR($p$) innovation series `dsArRandLp`. -/
theorem integral_dsArRandLp_eq_zero (hsq : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    ∫ ω, (dsArRandLp p φ ε μ t : Ω → ℝ) ω ∂μ = 0 := by
  have hsum := (summable_dsArRandLp_iff hξL2 hε hind t).mpr (hsq.2 t)
  rw [← inner_const_one_Lp, dsArRandLp, ← innerSL_apply_apply (𝕜 := ℝ),
    (innerSL ℝ (toLpOrZero μ (fun _ ↦ (1 : ℝ)))).map_tsum hsum, tsum_congr fun n ↦ ?_, tsum_zero]
  simp only [innerSL_apply_apply, inner_const_one_Lp]
  rw [integral_congr_ae (coeFn_toLpOrZero_of_memLp (memLp_principalDet_mul_eps hξL2 hε hind t _ _)),
    (indepFun_principalDet_eps hind t _ _).integral_fun_mul_eq_mul_integral
      (hξL2 t _).aestronglyMeasurable (hε.memLp _).aestronglyMeasurable,
    hε.integral_eq_zero, mul_zero]

omit [IsProbabilityMeasure μ] in
private lemma toLpOrZero_dsar_term (φ₀ : ℝ) (t : ℤ) (n : ℕ) :
    toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (φ₀ + ε (t - (n : ℤ)) ω)) =
      φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) +
        toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          ε (t - (n : ℤ)) ω) := by
  rw [show (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (φ₀ + ε (t - (n : ℤ)) ω)) = fun ω ↦
        φ₀ * principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) +
        principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω
      from funext fun _ ↦ by ring,
    toLpOrZero_add' ((hξL2 t _).const_mul φ₀) (memLp_principalDet_mul_eps hξL2 hε hind t _ _),
    toLpOrZero_smul' φ₀ (hξL2 t _)]

private lemma dsArWoldLp_hasSum_of_summable {φ₀ : ℝ} {t : ℤ}
    (hdet : Summable (fun n : ℕ ↦
      φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))))
    (hsq : Summable (fun n : ℕ ↦
      ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) ^ 2 ∂μ)) :
    HasSum (fun n : ℕ ↦ toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
      (φ₀ + ε (t - (n : ℤ)) ω))) (dsArWoldLp p φ φ₀ ε μ t) := by
  have hfun : (fun n : ℕ ↦ toLpOrZero μ
      (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (φ₀ + ε (t - (n : ℤ)) ω))) =
      fun n : ℕ ↦ φ₀ • toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ))) +
        toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          ε (t - (n : ℤ)) ω) :=
    funext fun n ↦ toLpOrZero_dsar_term hξL2 hε hind φ₀ t n
  rw [hfun]
  exact hdet.hasSum.add ((summable_dsArRandLp_iff hξL2 hε hind t).mpr hsq).hasSum

/-- Compact Wold–Cramér series form (eq. `WoldCramer1`) under `HasL2AbsSummableStochGreen`. -/
theorem dsArWoldLp_eq_tsum (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) (t : ℤ) :
    dsArWoldLp p φ φ₀ ε μ t =
      ∑' n : ℕ, toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (φ₀ + ε (t - (n : ℤ)) ω)) :=
  (dsArWoldLp_hasSum_of_summable hξL2 hε hind (summable_det_of_L2 hL2 φ₀ t)
    (hL2.hasSecondOrderSummable.2 t)).tsum_eq.symm

/-- Zero-drift specialization of `dsArWoldLp_eq_tsum` under `HasSecondOrderSummableStochGreen`. -/
theorem dsArWoldLp_zero_drift_eq_tsum (hsq : HasSecondOrderSummableStochGreen p φ μ) (t : ℤ) :
    dsArWoldLp p φ 0 ε μ t =
      ∑' n : ℕ, toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
        (0 + ε (t - (n : ℤ)) ω)) :=
  (dsArWoldLp_hasSum_of_summable hξL2 hε hind (by simp only [zero_smul]; exact summable_zero)
    (hsq.2 t)).tsum_eq.symm

private lemma solvesTVARMA_dsArWoldProcess_aux
    (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ) {φ₀ : ℝ}
    (hdet : ∀ t : ℤ, Summable (fun n : ℕ ↦
      φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))))
    (hsq : HasSecondOrderSummableStochGreen p φ μ) :
    SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε (dsArWoldProcess p φ φ₀ ε μ) μ := by
  rw [solvesTVARMA_dsar_iff]; intro t
  let y := dsArWoldProcess p φ φ₀ ε μ
  let sFun (u : ℤ) (N : ℕ) (ω : Ω) : ℝ := ∑ n ∈ Finset.range N,
    principalDet p (fun m r ↦ φ m r ω) u (u - (n : ℤ)) * (φ₀ + ε (u - (n : ℤ)) ω)
  let sLp (u : ℤ) (N : ℕ) : Lp ℝ 2 μ := ∑ n ∈ Finset.range N, toLpOrZero μ
    (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) u (u - (n : ℤ)) * (φ₀ + ε (u - (n : ℤ)) ω))
  have hsMem : ∀ u N, MemLp (sFun u N) 2 μ := fun u N ↦
    memLp_fun_finsetSum (Finset.range N) _ fun _ _ ↦ memLp_dsar_term hξL2 hε hind φ₀ u _
  have hsTend : ∀ u : ℤ, Tendsto (fun N : ℕ ↦ sLp u N) atTop (nhds (dsArWoldLp p φ φ₀ ε μ u)) :=
    fun u ↦ (dsArWoldLp_hasSum_of_summable hξL2 hε hind (hdet u) (hsq.2 u)).tendsto_sum_nat
  have hcs : ∀ {f : Ω → ℝ}, MemLp f 2 μ → ∀ u N,
      ∫ ω, |f ω| * |y u ω - sFun u N ω| ∂μ ≤
        ‖toLpOrZero μ f‖ * ‖dsArWoldLp p φ φ₀ ε μ u - sLp u N‖ := fun {f} hf u N ↦ by
    have hsub := toLpOrZero_sub' (memLp_dsArWoldProcess p φ φ₀ ε μ u) (hsMem u N)
    rw [toLpOrZero_dsArWoldProcess,
      toLpOrZero_finset_sum' (Finset.range N) _ fun _ _ ↦ memLp_dsar_term hξL2 hε hind φ₀ u _]
      at hsub
    have hle := integral_abs_mul_le_norm_mul_norm hf
      ((memLp_dsArWoldProcess p φ φ₀ ε μ u).sub (hsMem u N))
    change ∫ ω, |f ω| * |y u ω - sFun u N ω| ∂μ ≤
      ‖toLpOrZero μ f‖ * ‖toLpOrZero μ (fun ω ↦ y u ω - sFun u N ω)‖ at hle
    rwa [hsub] at hle
  have halg : ∀ N : ℕ, p ≤ N → ∀ ω : Ω, sFun t (N + 1) ω =
      φ₀ + (∑ m ∈ Finset.Icc 1 p, φ m t ω * sFun (t - (m : ℤ)) (N + 1 - m) ω) + ε t ω := by
    intro N hN ω; dsimp only [sFun]
    rw [Finset.sum_range_succ', Nat.cast_zero, sub_zero, principalDet_self, one_mul]
    have hstep : (∑ n ∈ Finset.range N, principalDet p (fun m r ↦ φ m r ω) t
          (t - ((n + 1 : ℕ) : ℤ)) * (φ₀ + ε (t - ((n + 1 : ℕ) : ℤ)) ω)) =
        ∑ m ∈ Finset.Icc 1 p, φ m t ω * ∑ k ∈ Finset.range (N + 1 - m),
          principalDet p (fun j r ↦ φ j r ω) (t - (m : ℤ)) ((t - (m : ℤ)) - (k : ℤ)) *
            (φ₀ + ε ((t - (m : ℤ)) - (k : ℤ)) ω) := by
      have h1 : ∀ n ∈ Finset.range N,
          principalDet p (fun m r ↦ φ m r ω) t (t - ((n + 1 : ℕ) : ℤ)) *
            (φ₀ + ε (t - ((n + 1 : ℕ) : ℤ)) ω) =
          ∑ m ∈ Finset.Icc 1 p, φ m t ω *
            (principalDet p (fun m r ↦ φ m r ω) (t - (m : ℤ)) (t - ((n + 1 : ℕ) : ℤ)) *
              (φ₀ + ε (t - ((n + 1 : ℕ) : ℤ)) ω)) := fun n _ ↦ by
        rw [principalDet_forward_rec p (fun m r ↦ φ m r ω) (by omega), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; rw [← Finset.mul_sum]; congr 1
      rw [show Finset.range N = Finset.range (m - 1) ∪ Finset.Ico (m - 1) N from by
            ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
        Finset.sum_eq_zero (fun n hn ↦ by
            have := Finset.mem_range.mp hn; rw [principalDet_of_lt _ _ (by omega), zero_mul]),
        zero_add]
      exact Finset.sum_nbij' (fun n ↦ n - (m - 1)) (fun k ↦ k + (m - 1))
        (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; omega))
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun n hn ↦ by have := Finset.mem_Ico.mp hn; omega) (fun _ _ ↦ by omega) fun n hn ↦ by
          have := Finset.mem_Ico.mp hn
          rw [show t - ((n + 1 : ℕ) : ℤ) = (t - (m : ℤ)) - ((n - (m - 1) : ℕ) : ℤ) by omega]
    rw [hstep]; ring
  let D (ω : Ω) : ℝ := y t ω - (φ₀ + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - (m : ℤ)) ω) + ε t ω)
  have hD_int : Integrable D μ :=
    ((memLp_dsArWoldProcess p φ φ₀ ε μ t).integrable one_le_two).sub
      (((integrable_const φ₀).add (integrable_finsetSum _ fun m hm ↦
        (hφL2 m hm t).integrable_mul (memLp_dsArWoldProcess p φ φ₀ ε μ _))).add
        ((hε.memLp t).integrable one_le_two))
  have hbound : ∀ N : ℕ, p ≤ N → ∫ ω, |D ω| ∂μ ≤
      ‖dsArWoldLp p φ φ₀ ε μ t - sLp t (N + 1)‖ + ∑ m ∈ Finset.Icc 1 p,
        ‖toLpOrZero μ (φ m t)‖ * ‖dsArWoldLp p φ φ₀ ε μ (t - (m : ℤ)) -
          sLp (t - (m : ℤ)) (N + 1 - m)‖ := fun N hN ↦ by
    have h1i : Integrable (fun ω ↦ |y t ω - sFun t (N + 1) ω|) μ :=
      (((memLp_dsArWoldProcess p φ φ₀ ε μ t).sub (hsMem t (N + 1))).integrable one_le_two).abs
    have hmi : ∀ m ∈ Finset.Icc 1 p, Integrable (fun ω ↦
        |φ m t ω| * |y (t - (m : ℤ)) ω - sFun (t - (m : ℤ)) (N + 1 - m) ω|) μ := fun m hm ↦
      (by simpa only [Real.norm_eq_abs] using (hφL2 m hm t).norm : MemLp _ 2 μ).integrable_mul
        (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          ((memLp_dsArWoldProcess p φ φ₀ ε μ (t - (m : ℤ))).sub (hsMem _ _)).norm)
    have hmono := integral_mono hD_int.abs (h1i.add (integrable_finsetSum _ hmi)) fun ω ↦ by
      rw [show D ω = (y t ω - sFun t (N + 1) ω) - ∑ m ∈ Finset.Icc 1 p,
          φ m t ω * (y (t - (m : ℤ)) ω - sFun (t - (m : ℤ)) (N + 1 - m) ω) from by
        dsimp only [D]; rw [halg N hN ω]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring]
      exact (abs_sub _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])) _)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add h1i (integrable_finsetSum _ hmi), integral_finsetSum _ hmi] at hmono
    have hc1 : ∫ ω, |y t ω - sFun t (N + 1) ω| ∂μ ≤
        ‖dsArWoldLp p φ φ₀ ε μ t - sLp t (N + 1)‖ := by
      have h := hcs (f := fun _ ↦ (1 : ℝ)) (memLp_const (1 : ℝ)) t (N + 1)
      simpa only [abs_one, one_mul, norm_toLpOrZero_one] using h
    exact hmono.trans (add_le_add hc1
      (Finset.sum_le_sum fun m hm ↦ hcs (f := φ m t) (hφL2 m hm t) (t - (m : ℤ)) (N + 1 - m)))
  have hlim0 : Tendsto (fun N : ℕ ↦ ‖dsArWoldLp p φ φ₀ ε μ t - sLp t (N + 1)‖ +
      ∑ m ∈ Finset.Icc 1 p, ‖toLpOrZero μ (φ m t)‖ *
        ‖dsArWoldLp p φ φ₀ ε μ (t - (m : ℤ)) - sLp (t - (m : ℤ)) (N + 1 - m)‖) atTop (nhds 0) := by
    have hfirst : Tendsto (fun N : ℕ ↦ ‖dsArWoldLp p φ φ₀ ε μ t - sLp t (N + 1)‖)
        atTop (nhds 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp
        ((hsTend t).comp (tendsto_add_atTop_nat 1))).congr fun _ ↦ norm_sub_rev _ _
    rw [show (0 : ℝ) = (0 : ℝ) + ∑ m ∈ Finset.Icc 1 p, ‖toLpOrZero μ (φ m t)‖ * (0 : ℝ) by simp]
    refine hfirst.add (tendsto_finsetSum (Finset.Icc 1 p) fun m _ ↦ ?_)
    have hsh : Tendsto (fun N : ℕ ↦ N + 1 - m) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K + m, fun N hN ↦ by omega⟩
    have hmn : Tendsto (fun N : ℕ ↦ ‖dsArWoldLp p φ φ₀ ε μ (t - (m : ℤ)) -
        sLp (t - (m : ℤ)) (N + 1 - m)‖) atTop (nhds 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp
        ((hsTend (t - (m : ℤ))).comp hsh)).congr fun _ ↦ norm_sub_rev _ _
    exact hmn.const_mul _
  have hint0 : ∫ ω, |D ω| ∂μ = 0 := le_antisymm
    (ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨p, hbound⟩)) (integral_nonneg fun _ ↦ abs_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hD_int.abs).mp hint0]
    with _ hω; exact sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- **Theorem 8**: under `HasL2AbsSummableStochGreen`,
`dsArWoldProcess` solves the DS-AR($p$) equation (`STVAR`) almost everywhere. -/
theorem theorem_dsar_wold_repr (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ)
    (hL2 : HasL2AbsSummableStochGreen p φ μ) (φ₀ : ℝ) :
    SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε (dsArWoldProcess p φ φ₀ ε μ) μ :=
  solvesTVARMA_dsArWoldProcess_aux hξL2 hε hind hφL2 (summable_det_of_L2 hL2 φ₀)
    hL2.hasSecondOrderSummable

/-- **Zero-drift Theorem 8**: when $\phi_0 = 0$, second-order summability alone suffices. -/
theorem theorem_dsar_wold_repr_zero_drift (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ)
    (hsq : HasSecondOrderSummableStochGreen p φ μ) :
    SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ε (dsArWoldProcess p φ 0 ε μ) μ :=
  solvesTVARMA_dsArWoldProcess_aux hξL2 hε hind hφL2
    (fun _ ↦ by simp only [zero_smul]; exact summable_zero) hsq

end WoldCramerDSARProofs
end WoldCramerDSAR

/-! ### 3. Theorem 9: Strictly Stationary DS-AR($p$) Solutions -/

section StationaryDSAR
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Strict stationarity of $\{\phi_{mt}\}_{1 \le m \le p}$: time shifts preserve the path law. -/
def IsStrictlyStationaryCoeffs (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ d : ℤ, Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω) μ =
    Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) μ

@[grind =] theorem isStrictlyStationaryCoeffs_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsStrictlyStationaryCoeffs p φ μ ↔ ∀ d : ℤ,
      Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω) μ =
        Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) μ := Iff.rfl

/-- Joint strict stationarity of the coefficient–innovation pair $(\phi, \varepsilon)$. -/
def IsStrictlyStationaryPair (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) :
    Prop :=
  ∀ d : ℤ, Measure.map
      (fun ω ↦ (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω, fun r : ℤ ↦ ε (r + d) ω)) μ =
    Measure.map
      (fun ω ↦ (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω, fun r : ℤ ↦ ε r ω)) μ

@[grind =] theorem isStrictlyStationaryPair_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
    {μ : Measure Ω} : IsStrictlyStationaryPair p φ ε μ ↔ ∀ d : ℤ, Measure.map
      (fun ω ↦ (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω, fun r : ℤ ↦ ε (r + d) ω)) μ =
    Measure.map
      (fun ω ↦ (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω, fun r : ℤ ↦ ε r ω)) μ := Iff.rfl

/-- Strict stationarity of a real-valued discrete-time stochastic process `y : ℤ → Ω → ℝ`. -/
def IsStrictlyStationaryProcess (y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ d : ℤ, Measure.map (fun ω (r : ℤ) ↦ y (r + d) ω) μ = Measure.map (fun ω (r : ℤ) ↦ y r ω) μ

@[grind =] theorem isStrictlyStationaryProcess_iff {y : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsStrictlyStationaryProcess y μ ↔ ∀ d : ℤ,
      Measure.map (fun ω (r : ℤ) ↦ y (r + d) ω) μ = Measure.map (fun ω (r : ℤ) ↦ y r ω) μ :=
  Iff.rfl

private lemma measurable_coeffPath {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
    (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable (φ m r)) (d : ℤ) :
    Measurable (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω) :=
  Measurable.of_eval fun m ↦ Measurable.of_eval fun r ↦
    hφm ((m : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (r + d)

/-- Marginal strict stationarity of the coefficients from joint strict stationarity of `(φ, ε)`. -/
theorem IsStrictlyStationaryPair.coeffs {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
    {μ : Measure Ω} (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable (φ m r))
    (hεm : ∀ r : ℤ, Measurable (ε r)) (hstat : IsStrictlyStationaryPair p φ ε μ) :
    IsStrictlyStationaryCoeffs p φ μ := fun d ↦ by
  have hc0 : Measurable (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) := by
    simpa only [add_zero] using measurable_coeffPath hφm 0
  have h1 := congrArg (Measure.map Prod.fst) (hstat d)
  rwa [Measure.map_map measurable_fst ((measurable_coeffPath hφm d).prodMk
      (Measurable.of_eval fun r ↦ hεm (r + d))),
    Measure.map_map measurable_fst (hc0.prodMk (Measurable.of_eval hεm))] at h1

section StationaryMoments
variable {μ : Measure Ω} {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ}
  (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable (φ m r))
  (hstat : IsStrictlyStationaryCoeffs p φ μ)
include hφm hstat

private lemma integral_comp_principalDet_stationary (F : ℝ → ℝ) (hF : Measurable F)
    (t : ℤ) (k : ℕ) :
    ∫ ω, F (principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) ∂μ =
      ∫ ω, F (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ∂μ := by
  let d : ℤ := t - ((k : ℤ) + 1)
  let G : (Fin p → ℤ → ℝ) → ℝ := fun g ↦ F (principalDet p (piToArCoeff p g) ((k : ℤ) + 1) 1)
  have hG : Measurable G := hF.comp (measurable_principalDet_pi p ((k : ℤ) + 1) 1)
  have hm0 : Measurable (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) := by
    simpa only [add_zero] using measurable_coeffPath hφm 0
  calc ∫ ω, F (principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) ∂μ
    _ = ∫ ω, G (fun m r ↦ φ ((m : ℕ) + 1) (r + d) ω) ∂μ := integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only [G]; congr 1
        rw [principalDet_piToArCoeff_eq p (fun m r ω ↦ φ m (r + d) ω) ((k : ℤ) + 1) 1 ω,
          principalDet_shift p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1 d]
        congr 1 <;> dsimp only [d] <;> omega)
    _ = ∫ g, G g ∂(Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω) μ) :=
        (integral_map (measurable_coeffPath hφm d).aemeasurable
          hG.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ g, G g ∂(Measure.map (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω) μ) := by
        rw [hstat d]
    _ = ∫ ω, G (fun m r ↦ φ ((m : ℕ) + 1) r ω) ∂μ :=
        integral_map hm0.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable
    _ = ∫ ω, F (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only [G]; congr 1; exact principalDet_piToArCoeff_eq p φ ((k : ℤ) + 1) 1 ω)

/-- Shift-invariance $\mathbb{E}[\xi(t, t - k)] = \mathbb{E}[\xi(k + 1, 1)]$. -/
theorem integral_principalDet_stationary (t : ℤ) (k : ℕ) :
    ∫ ω, principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)) ∂μ =
      ∫ ω, principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1 ∂μ :=
  integral_comp_principalDet_stationary hφm hstat id measurable_id t k

/-- Shift-invariance $\mathbb{E}[\xi^2(t, t - k)] = \mathbb{E}[\xi^2(k + 1, 1)]$. -/
theorem integral_sq_principalDet_stationary (t : ℤ) (k : ℕ) :
    ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ))) ^ 2 ∂μ =
      ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ :=
  integral_comp_principalDet_stationary hφm hstat (fun x ↦ x ^ 2) (measurable_id.pow_const 2) t k

/-- Shift-invariance $\|\xi(t, t - k)\|_{L^2(\mu)} = \|\xi(k + 1, 1)\|_{L^2(\mu)}$. -/
theorem norm_toLpOrZero_principalDet_stationary
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
    (t : ℤ) (k : ℕ) :
    ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (k : ℤ)))‖ =
      ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_toLpOrZero_eq_integral_sq (hξL2 t _), norm_sq_toLpOrZero_eq_integral_sq (hξL2 _ 1),
      integral_sq_principalDet_stationary hφm hstat t k]

/-- Basepoint equivalence for first-order absolute summability. -/
theorem hasFirstOrderAbsSummableStochGreen_iff_basepoint
    (hξInt : ∀ t s : ℤ, Integrable (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) μ) :
    HasFirstOrderAbsSummableStochGreen p φ μ ↔
      Summable (fun k : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1 ∂μ|) := by
  simp_rw [hasFirstOrderAbsSummableStochGreen_iff, integral_principalDet_stationary hφm hstat]
  exact ⟨fun h ↦ h.2 0, fun h ↦ ⟨fun t n ↦ hξInt t (t - (n : ℤ)), fun _ ↦ h⟩⟩

/-- Basepoint equivalence for second-order summability. -/
theorem hasSecondOrderSummableStochGreen_iff_basepoint
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ) :
    HasSecondOrderSummableStochGreen p φ μ ↔
      Summable (fun k : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ) := by
  simp_rw [hasSecondOrderSummableStochGreen_iff, integral_sq_principalDet_stationary hφm hstat]
  exact ⟨fun h ↦ h.2 0, fun h ↦ ⟨fun t n ↦ hξL2 t (t - (n : ℤ)), fun _ ↦ h⟩⟩

/-- Basepoint equivalence for $L^2$-norm summability. -/
theorem hasL2AbsSummableStochGreen_iff_basepoint
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ) :
    HasL2AbsSummableStochGreen p φ μ ↔
      Summable (fun k : ℕ ↦
        ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1)‖) := by
  simp_rw [hasL2AbsSummableStochGreen_iff, norm_toLpOrZero_principalDet_stationary hφm hstat hξL2]
  exact ⟨fun h ↦ h.2 0, fun h ↦ ⟨fun t n ↦ hξL2 t (t - (n : ℤ)), fun _ ↦ h⟩⟩

end StationaryMoments

section StationaryWold
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
  {σSq : ℝ}
  (hφm : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, Measurable (φ m r))
  (hεm : ∀ r : ℤ, Measurable (ε r))
  (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
  (hε : IsInnovationProcess ε (fun _ ↦ σSq) μ)
  (hind : IndepFun (fun ω (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω)
    (fun ω (r : ℤ) ↦ ε r ω) μ)
  (hstat : IsStrictlyStationaryPair p φ ε μ)
include hφm hεm hξL2 hε hind hstat

private lemma isStrictlyStationaryProcess_dsArWoldProcess_aux {φ₀ : ℝ}
    (hdet : ∀ t : ℤ, Summable (fun n : ℕ ↦
      φ₀ • toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)))))
    (hsq : HasSecondOrderSummableStochGreen p φ μ) :
    IsStrictlyStationaryProcess (dsArWoldProcess p φ φ₀ ε μ) μ := by
  let E := (Fin p → ℤ → ℝ) × (ℤ → ℝ)
  let P (d : ℤ) (ω : Ω) : E :=
    (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) (r + d) ω, fun r : ℤ ↦ ε (r + d) ω)
  have hPm : ∀ d : ℤ, Measurable (P d) := fun d ↦
    (measurable_coeffPath hφm d).prodMk (Measurable.of_eval fun r ↦ hεm (r + d))
  let ν : Measure E := Measure.map (P 0) μ
  have hν_shift : ∀ d : ℤ, Measure.map (P d) μ = ν := fun d ↦ by
    dsimp only [ν]; rw [show P 0 = fun ω ↦ (fun (m : Fin p) (r : ℤ) ↦ φ ((m : ℕ) + 1) r ω,
      fun r : ℤ ↦ ε r ω) from by ext ω m r <;> simp [P]]; exact hstat d
  have hnorm_map : ∀ {f g : E → ℝ} (d : ℤ), Measurable f → Measurable g → MemLp f 2 ν →
      MemLp g 2 ν → MemLp (fun ω ↦ f (P d ω)) 2 μ → MemLp (fun ω ↦ g (P d ω)) 2 μ →
      ‖toLpOrZero μ (fun ω ↦ f (P d ω)) - toLpOrZero μ (fun ω ↦ g (P d ω))‖ =
        ‖toLpOrZero ν f - toLpOrZero ν g‖ := fun {f g} d hf hg hfv hgv hfm hgm ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← toLpOrZero_sub' hfm hgm, ← toLpOrZero_sub' hfv hgv,
        norm_sq_toLpOrZero_eq_integral_sq (f := fun ω ↦ f (P d ω) - g (P d ω)) (hfm.sub hgm),
        norm_sq_toLpOrZero_eq_integral_sq (f := fun x ↦ f x - g x) (hfv.sub hgv), ← hν_shift d]
      exact (integral_map (hPm d).aemeasurable
        ((hf.sub hg).pow_const 2).stronglyMeasurable.aestronglyMeasurable).symm
  let G (t : ℤ) (N : ℕ) (x : E) : ℝ := ∑ n ∈ Finset.range N,
    principalDet p (piToArCoeff p x.1) t (t - (n : ℤ)) * (φ₀ + x.2 (t - (n : ℤ)))
  have hGm : ∀ t N, Measurable (G t N) := fun t N ↦ Finset.measurable_sum (Finset.range N) fun _ _ ↦
    ((measurable_principalDet_pi p t _).comp measurable_fst).mul
      (measurable_const.add ((measurable_pi_apply _).comp measurable_snd))
  have hG_comp : ∀ d t N ω, G t N (P d ω) = ∑ n ∈ Finset.range N,
      principalDet p (fun m r ↦ φ m r ω) (t + d) (t + d - (n : ℤ)) *
        (φ₀ + ε (t + d - (n : ℤ)) ω) := fun d t N ω ↦ Finset.sum_congr rfl fun n _ ↦ by
    dsimp only [P]
    rw [principalDet_piToArCoeff_eq p (fun m r ω ↦ φ m (r + d) ω) t _ ω,
      principalDet_shift p (fun m r ↦ φ m r ω) t _ d,
      show t - (n : ℤ) + d = t + d - (n : ℤ) by ring]
  have hG_mem : ∀ d t N, MemLp (fun ω ↦ G t N (P d ω)) 2 μ := fun d t N ↦ by
    rw [funext (hG_comp d t N)]
    exact memLp_fun_finsetSum (Finset.range N) _ fun _ _ ↦ memLp_dsar_term hξL2 hε hind φ₀ _ _
  have hG_tend : ∀ d t, Tendsto (fun N : ℕ ↦ toLpOrZero μ (fun ω ↦ G t N (P d ω))) atTop
      (nhds (dsArWoldLp p φ φ₀ ε μ (t + d))) := fun d t ↦ by
    rw [show (fun N : ℕ ↦ toLpOrZero μ (fun ω ↦ G t N (P d ω))) = fun N : ℕ ↦
        ∑ n ∈ Finset.range N, toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) (t + d)
          (t + d - (n : ℤ)) * (φ₀ + ε (t + d - (n : ℤ)) ω)) from funext fun N ↦ by
      rw [funext (hG_comp d t N)]
      exact toLpOrZero_finset_sum' (Finset.range N) _ fun _ _ ↦ memLp_dsar_term hξL2 hε hind φ₀ _ _]
    exact (dsArWoldLp_hasSum_of_summable hξL2 hε hind (hdet _) (hsq.2 _)).tendsto_sum_nat
  have hG_mem_ν : ∀ t N, MemLp (G t N) 2 ν := fun t N ↦
    (memLp_two_iff_integrable_sq (hGm t N).stronglyMeasurable.aestronglyMeasurable).mpr
      ((integrable_map_measure ((hGm t N).pow_const 2).stronglyMeasurable.aestronglyMeasurable
        (hPm 0).aemeasurable).mpr (hG_mem 0 t N).integrable_sq)
  have hZ : ∀ t : ℤ, ∃ z : E → ℝ, Measurable z ∧
      ∀ d : ℤ, dsArWoldProcess p φ φ₀ ε μ (t + d) =ᵐ[μ] fun ω ↦ z (P d ω) := fun t ↦ by
    have hG_cauchy : CauchySeq (fun N : ℕ ↦ toLpOrZero ν (G t N)) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hG_tend 0 t).cauchySeq ε hε
        exact ⟨K, fun m hm n hn ↦ by
          rw [dist_eq_norm, ← hnorm_map 0 (hGm t m) (hGm t n) (hG_mem_ν t m) (hG_mem_ν t n)
            (hG_mem 0 t m) (hG_mem 0 t n), ← dist_eq_norm]; exact hK m hm n hn⟩
    obtain ⟨Z, hZlim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
    let z : E → ℝ := (Lp.aestronglyMeasurable Z).mk Z
    have hzm : Measurable z := (Lp.aestronglyMeasurable Z).stronglyMeasurable_mk.measurable
    have hz_mem_ν : MemLp z 2 ν := (Lp.memLp Z).ae_eq (Lp.aestronglyMeasurable Z).ae_eq_mk
    have hZ_eq : Z = toLpOrZero ν z := by
      rw [toLpOrZero_of_memLp hz_mem_ν]
      exact Lp.ext ((Lp.aestronglyMeasurable Z).ae_eq_mk.trans (MemLp.coeFn_toLp hz_mem_ν).symm)
    refine ⟨z, hzm, fun d ↦ ?_⟩
    have hz_mem_μ : MemLp (fun ω ↦ z (P d ω)) 2 μ :=
      (memLp_two_iff_integrable_sq (hzm.comp (hPm d)).stronglyMeasurable.aestronglyMeasurable).mpr
        ((integrable_map_measure (hzm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
          (hPm d).aemeasurable).mp (by rw [hν_shift d]; exact hz_mem_ν.integrable_sq))
    have hlim_z : Tendsto (fun N : ℕ ↦ toLpOrZero μ (fun ω ↦ G t N (P d ω))) atTop
        (nhds (toLpOrZero μ (fun ω ↦ z (P d ω)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hnorm_map d (hGm t _) hzm (hG_mem_ν t _) hz_mem_ν (hG_mem d t _) hz_mem_μ, ← hZ_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hZlim
    change (dsArWoldLp p φ φ₀ ε μ (t + d) : Ω → ℝ) =ᵐ[μ] _
    rw [tendsto_nhds_unique (hG_tend d t) hlim_z]; exact coeFn_toLpOrZero_of_memLp hz_mem_μ
  choose z hzm hz_ae using hZ; intro d
  have hae_d :
      (fun ω (r : ℤ) ↦ dsArWoldProcess p φ φ₀ ε μ (r + d) ω) =ᵐ[μ] (fun x r ↦ z r x) ∘ P d :=
    (ae_all_iff.mpr fun r ↦ hz_ae r d).mono fun _ hω ↦ funext hω
  have hr0 : ∀ r : ℤ, dsArWoldProcess p φ φ₀ ε μ r =ᵐ[μ] fun ω ↦ z r (P 0 ω) := fun r ↦ by
    simpa only [add_zero] using hz_ae r 0
  have hae_0 :
      (fun ω (r : ℤ) ↦ dsArWoldProcess p φ φ₀ ε μ r ω) =ᵐ[μ] (fun x r ↦ z r x) ∘ P 0 :=
    (ae_all_iff.mpr hr0).mono fun _ hω ↦ funext hω
  rw [Measure.map_congr hae_d, Measure.map_congr hae_0,
    ← Measure.map_map (Measurable.of_eval hzm) (hPm d),
    ← Measure.map_map (Measurable.of_eval hzm) (hPm 0), hν_shift d]

/-- Strict stationarity of `dsArWoldProcess` under `HasL2AbsSummableStochGreen`. -/
theorem isStrictlyStationaryProcess_dsArWoldProcess (hL2 : HasL2AbsSummableStochGreen p φ μ)
    (φ₀ : ℝ) : IsStrictlyStationaryProcess (dsArWoldProcess p φ φ₀ ε μ) μ :=
  isStrictlyStationaryProcess_dsArWoldProcess_aux hφm hεm hξL2 hε hind hstat
    (summable_det_of_L2 hL2 φ₀) hL2.hasSecondOrderSummable

/-- Zero-drift strict stationarity of `dsArWoldProcess` under `HasSecondOrderSummableStochGreen`. -/
theorem isStrictlyStationaryProcess_dsArWoldProcess_zero_drift
    (hsq : HasSecondOrderSummableStochGreen p φ μ) :
    IsStrictlyStationaryProcess (dsArWoldProcess p φ 0 ε μ) μ :=
  isStrictlyStationaryProcess_dsArWoldProcess_aux hφm hεm hξL2 hε hind hstat
    (fun _ ↦ by simp only [zero_smul]; exact summable_zero) hsq

/-- **Zero-drift Theorem 9**: exact `iff` characterization of $L^2$
convergence of the Wold–Cramér series for strictly stationary `(φ, ε)` with $\phi_0 = 0$. -/
theorem theorem_dsar_stationary_wold_zero_drift
    (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ) :
    ((∀ t : ℤ, Summable (fun n : ℕ ↦ toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) * ε (t - (n : ℤ)) ω))) ↔
      Summable (fun k : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ)) ∧
    (Summable (fun k : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ) →
      SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ε (dsArWoldProcess p φ 0 ε μ) μ ∧
      IsStrictlyStationaryProcess (dsArWoldProcess p φ 0 ε μ) μ) := by
  have hsc := hstat.coeffs hφm hεm
  refine ⟨by simp_rw [summable_dsArRandLp_iff hξL2 hε hind]
             exact ⟨fun h ↦ (hasSecondOrderSummableStochGreen_iff_basepoint hφm hsc hξL2).mp
               ⟨fun t n ↦ hξL2 t (t - (n : ℤ)), h⟩,
               fun h ↦ ((hasSecondOrderSummableStochGreen_iff_basepoint hφm hsc hξL2).mpr h).2⟩,
    fun hbase ↦ ?_⟩
  have hsq := (hasSecondOrderSummableStochGreen_iff_basepoint hφm hsc hξL2).mpr hbase
  exact ⟨theorem_dsar_wold_repr_zero_drift hξL2 hε hind hφL2 hsq,
    isStrictlyStationaryProcess_dsArWoldProcess_zero_drift hφm hεm hξL2 hε hind hstat hsq⟩

/-- **Theorem 9 (`\label{THEORDSARWC}`, general drift $\phi_0 \in \mathbb{R}$)**: sufficiency of
basepoint $L^2$-norm summability for a strictly stationary Wold–Cramér solution and necessity of
both basepoint summability conditions from $L^2$ convergence. -/
theorem theorem_dsar_stationary_wold (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ)
    (φ₀ : ℝ) :
    (Summable (fun k : ℕ ↦
        ‖toLpOrZero μ (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1)‖) →
      (∀ t : ℤ, HasSum (fun n : ℕ ↦ toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          (φ₀ + ε (t - (n : ℤ)) ω))) (dsArWoldLp p φ φ₀ ε μ t)) ∧
      SolvesTVARMA p 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ φ₀) ε (dsArWoldProcess p φ φ₀ ε μ) μ ∧
      IsStrictlyStationaryProcess (dsArWoldProcess p φ φ₀ ε μ) μ) ∧
    ((∀ t : ℤ, Summable (fun n : ℕ ↦ toLpOrZero μ
        (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t (t - (n : ℤ)) *
          (φ₀ + ε (t - (n : ℤ)) ω)))) →
      Summable (fun k : ℕ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1) ^ 2 ∂μ) ∧
      (φ₀ ≠ 0 → Summable
        (fun k : ℕ ↦ |∫ ω, principalDet p (fun m r ↦ φ m r ω) ((k : ℤ) + 1) 1 ∂μ|))) := by
  have hsc := hstat.coeffs hφm hεm
  refine ⟨fun hbase ↦ ?_, fun hsum_all ↦ ?_⟩
  · have hL2 := (hasL2AbsSummableStochGreen_iff_basepoint hφm hsc hξL2).mpr hbase
    exact ⟨fun t ↦ dsArWoldLp_hasSum_of_summable hξL2 hε hind (summable_det_of_L2 hL2 φ₀ t)
        (hL2.hasSecondOrderSummable.2 t),
      theorem_dsar_wold_repr hξL2 hε hind hφL2 hL2 φ₀,
      isStrictlyStationaryProcess_dsArWoldProcess hφm hεm hξL2 hε hind hstat hL2 φ₀⟩
  · have hsum := hsum_all 0
    rw [funext fun n ↦ toLpOrZero_dsar_term hξL2 hε hind φ₀ 0 n] at hsum
    obtain ⟨hdet, hrand⟩ := (summable_add_iff_of_orthogonal fun i j ↦ by
      rw [inner_smul_left, conj_trivial,
        inner_principalDet_principalDet_mul_eps hξL2 hε hind 0 i j, mul_zero]).mp hsum
    refine ⟨((summable_dsArRandLp_iff hξL2 hε hind 0).mp hrand).congr fun k ↦
      integral_sq_principalDet_stationary hφm hsc 0 k, fun hφ0 ↦ ?_⟩
    have h1 := ((innerSL ℝ (toLpOrZero μ (fun _ ↦ (1 : ℝ)))).hasSum hdet.hasSum).summable.congr
      fun n ↦ by
        simp only [innerSL_apply_apply, inner_smul_right, inner_const_one_Lp]
        rw [integral_congr_ae (coeFn_toLpOrZero_of_memLp (hξL2 0 _))]
    have h3 : Summable (fun n : ℕ ↦
        ∫ ω, principalDet p (fun m r ↦ φ m r ω) 0 (0 - (n : ℤ)) ∂μ) := by
      simpa only [inv_mul_cancel_left₀ hφ0] using h1.mul_left φ₀⁻¹
    exact (h3.congr fun k ↦ integral_principalDet_stationary hφm hsc 0 k).abs

end StationaryWold
end StationaryDSAR


end Papers.arxiv_2110_06168
