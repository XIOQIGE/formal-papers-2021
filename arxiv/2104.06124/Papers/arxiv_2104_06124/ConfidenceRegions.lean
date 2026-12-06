module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2104_06124.CauchyLogMoments
public import Papers.arxiv_2104_06124.ComplexDeltaCLT

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Confidence Disc, Square, and Coordinate Intervals for Cauchy Distributions

Central limit theorems for sample mean complex logarithms and sample geometric means of i.i.d.
Cauchy random variables, finite-sample expectations and strong/weak consistency of sample
log-variances, studentized central limit theorems, asymptotic `1 - α` confidence discs, squares,
and coordinate intervals, and the canonical infinite product i.i.d. Cauchy sample space under
standard Lean axioms for Yuichi Akaoka, Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and
square for Cauchy distributions"*, `arXiv:2104.06124`.

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`),
Section 3 (`lines 468–695`): Lemma 3.1, Lemma 3.3, Lemma 3.4,
Theorem 3.5, Corollary 3.6, and
Corollary 3.7. See `README.md ## Formalization Notes` regarding
`cauchySampleLogVar` (`Eq. (3)`, `lines 518–520`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

private lemma sub_one_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < (N : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma identDistrib_of_hasLaw {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {ν : Measure α} {X Y : Ω → α}
    (hX : HasLaw X ν P) (hY : HasLaw Y ν P) {φ : α → β} (hφ : Measurable φ) :
    IdentDistrib (fun ω ↦ φ (X ω)) (fun ω ↦ φ (Y ω)) P P :=
  (IdentDistrib.mk hX.aemeasurable hY.aemeasurable (hX.map_eq.trans hY.map_eq.symm)).comp hφ

@[fun_prop]
theorem measurable_cauchySampleLogVarCorrected {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) (N : ℕ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, Measurable (X j)) :
    Measurable (cauchySampleLogVarCorrected k N X) := by
  rw [cauchySampleLogVarCorrected_def]
  have hlog (j : ℕ) (hj : j ∈ Finset.range N) :
      Measurable (fun ω ↦ cauchyBranchLog k (X j ω : ℂ)) :=
    (measurable_cauchyBranchLog k).comp
      (Complex.continuous_ofReal.measurable.comp (hX j (Finset.mem_range.mp hj)))
  have hmean := (Finset.measurable_sum (Finset.range N) hlog).const_mul ((N : ℂ)⁻¹)
  exact (Finset.measurable_sum (Finset.range N) fun j hj ↦
    (continuous_norm.measurable.comp ((hlog j hj).sub hmean)).pow_const 2).const_mul _

/-- Deterministic decomposition relating `cauchySampleLogVar` and `cauchySampleLogVarCorrected`. -/
theorem cauchySampleLogVar_eq_corrected_add {Ω : Type*} {N : ℕ} (hN : 2 ≤ N) (k : ℤ)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    cauchySampleLogVar k N X ω = cauchySampleLogVarCorrected k N X ω +
      ((N : ℝ) - 1)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 := by
  let z : ℕ → ℂ := fun j ↦ cauchyBranchLog k (X j ω : ℂ)
  let μz : ℂ := (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, z j
  have hμ : ∑ j ∈ Finset.range N, z j = (N : ℂ) * μz := by
    dsimp [μz]; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hre : ∑ j ∈ Finset.range N, (z j).re = (N : ℝ) * μz.re := by
    have h := congrArg Complex.re hμ
    rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero] at h
    exact h
  have him : ∑ j ∈ Finset.range N, (z j).im = (N : ℝ) * μz.im := by
    have h := congrArg Complex.im hμ
    rw [Complex.im_sum, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero] at h
    exact h
  have hpt (j : ℕ) : ‖z j - μz‖ ^ 2 =
      ‖z j‖ ^ 2 - (2 * μz.re * (z j).re + 2 * μz.im * (z j).im) + ‖μz‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hμ_sq : ‖μz‖ ^ 2 = μz.re ^ 2 + μz.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum_diff : ∑ j ∈ Finset.range N, ‖z j - μz‖ ^ 2 =
      (∑ j ∈ Finset.range N, ‖z j‖ ^ 2) - (N : ℝ) * ‖μz‖ ^ 2 := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hre, him, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ_sq]; ring
  rw [cauchySampleLogVar_apply, cauchySampleLogVarCorrected_apply]
  change ((N : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.range N, ‖z j‖ ^ 2) - ‖μz‖ ^ 2 =
    ((N : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.range N, ‖z j - μz‖ ^ 2) + ((N : ℝ) - 1)⁻¹ * ‖μz‖ ^ 2
  rw [hsum_diff]; field_simp [(sub_one_pos_of_two_le hN).ne']; ring

private lemma memLp_sum_range {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (N : ℕ) {f : ℕ → Ω → E} (hf : ∀ j, MemLp (f j) p P) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.range N, f j ω) p P := by
  induction N with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (hf n)

private lemma integrable_and_integral_sum_range {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) {f : ℕ → Ω → E}
    (hf : ∀ j, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range N, f j ω) P ∧
      ∫ ω, (∑ j ∈ Finset.range N, f j ω) ∂P = ∑ j ∈ Finset.range N, ∫ ω, f j ω ∂P := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]; refine ⟨ih.1.add (hf n), ?_⟩
    rw [integral_add ih.1 (hf n), ih.2]

private lemma variance_finset_sum_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {U : ℕ → Ω → ℝ}
    (hLp : ∀ j ∈ Finset.range N, MemLp (U j) 2 P) (hind : ∀ {i j : ℕ}, i ≠ j → U i ⟂ᵢ[P] U j) :
    Var[fun ω ↦ ∑ j ∈ Finset.range N, U j ω; P] = ∑ j ∈ Finset.range N, Var[U j; P] := by
  rw [show (fun ω ↦ ∑ j ∈ Finset.range N, U j ω) = ∑ j ∈ Finset.range N, U j by
    ext ω; simp [Finset.sum_apply], variance_sum' hLp]
  refine Finset.sum_congr rfl fun i hi ↦ (Finset.sum_eq_single i
    (fun j hj hij ↦ (hind hij.symm).covariance_eq_zero (hLp i hi) (hLp j hj))
    (fun hi' ↦ (hi' hi).elim)).trans (covariance_self (hLp i hi).aemeasurable)

private lemma studentized_clt_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G D : ℕ → Ω → ℂ} {γ d : ℂ} (hd : d ≠ 0)
    (hU : TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) / d) * (G N ω - γ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    (hG_meas : ∀ N, AEMeasurable (G N) P) (hD_meas : ∀ N, AEMeasurable (D N) P)
    (hD_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ D N ω) atTop (𝓝 d))
    (hD_ne : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, D N ω ≠ 0) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) / D N ω) * (G N ω - γ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let W : ℕ → Ω → ℂ := fun N ω ↦ d / D N ω
  have hW_meas (N : ℕ) : AEMeasurable (W N) P := aemeasurable_const.div (hD_meas N)
  have hW_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ W N ω) atTop (𝓝 (1 : ℂ)) := by
    filter_upwards [hD_ae] with ω hDω
    have hdiv := (tendsto_const_nhds (x := d)).div hDω hd; rwa [div_self hd] at hdiv
  have hW_inm := tendstoInMeasure_of_tendsto_ae (fun N ↦ (hW_meas N).aestronglyMeasurable) hW_ae
  have hprod := (hU.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := W) (c := (1 : ℂ))
    (g := fun p : ℂ × ℂ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst) hW_meas
    (fun ε hε ↦ ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendstoInMeasure_iff_dist.mp hW_inm ε hε)).congr fun _ ↦ rfl)).congr
    (fun _ ↦ Filter.EventuallyEq.rfl) (Filter.Eventually.of_forall fun z ↦ one_mul z)
  refine ⟨fun N : ℕ ↦ (aemeasurable_const.div (hD_meas N)).mul ((hG_meas N).sub_const γ),
    aemeasurable_id, hprod.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  apply ProbabilityMeasure.toMeasure_injective; refine Measure.map_congr ?_
  filter_upwards [hD_ne hN] with ω hD0; dsimp only [W]; field_simp [hd, hD0]

private lemma studentized_coord_mem_Icc_iff {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s)
    {g : ℂ} (hg : g ≠ 0) (γ : ℂ) (L : ℂ →ₗ[ℝ] ℝ) (q : ℝ) :
    L ((((Real.sqrt (N : ℝ) : ℝ) : ℂ) / ((Real.sqrt s * ‖g‖ : ℝ) : ℂ)) * (g - γ)) ∈
      Icc (-(q / Real.sqrt 2)) (q / Real.sqrt 2) ↔
    L γ ∈ Icc (L g - (Real.sqrt s * ‖g‖ / Real.sqrt (2 * (N : ℝ))) * q)
      (L g + (Real.sqrt s * ‖g‖ / Real.sqrt (2 * (N : ℝ))) * q) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let c : ℝ := Real.sqrt (N : ℝ) / (Real.sqrt s * ‖g‖)
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hN_pos) (mul_pos (Real.sqrt_pos.mpr hs) hm)
  have hrad : (Real.sqrt s * ‖g‖ / Real.sqrt (2 * (N : ℝ))) * q = (q / Real.sqrt 2) / c := by
    dsimp [c]; rw [Real.sqrt_mul zero_le_two (N : ℝ)]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hN_pos).ne',
      (Real.sqrt_pos.mpr hs).ne', hm.ne']
  rw [show (((Real.sqrt (N : ℝ) : ℝ) : ℂ) / ((Real.sqrt s * ‖g‖ : ℝ) : ℂ)) * (g - γ) =
    c • (g - γ) by simp [c, Complex.real_smul], map_smul, map_sub, smul_eq_mul, hrad,
    mem_Icc, mem_Icc, mul_comm c, ← le_div_iff₀ hc_pos, ← div_le_iff₀ hc_pos, neg_div]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

section StandingSample

variable (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### 1. Central Limit Theorems for Complex Logarithms and Sample Geometric Mean -/

/-- Central limit theorem for the sample mean of `cauchyBranchLog k (X_j)` of i.i.d. `C(μ, σ)`. -/
theorem tendstoInDistribution_sampleMean_cauchyBranchLog [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ ((Real.sqrt (N : ℝ) / Real.sqrt (cauchyLogVar μ σ) :
      ℝ) : ℂ) * (((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)) -
      cauchyBranchLog k (cauchyComplexParam μ σ)))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hφ : Measurable (fun x : ℝ ↦ cauchyBranchLog k (x : ℂ)) :=
    (measurable_cauchyBranchLog k).comp Complex.continuous_ofReal.measurable
  exact tendstoInDistribution_properComplex_iid (cauchyLogVar_pos μ hσ)
    (hindep.comp (fun _ x ↦ cauchyBranchLog k (x : ℂ)) (fun _ ↦ hφ))
    (fun j ↦ identDistrib_of_hasLaw (hlaw j) (hlaw 0) hφ)
    (cauchy_branchLog_sub_isProper μ hσ k (hlaw 0)) (cauchy_branchLog_variance μ hσ k (hlaw 0))

/-- Central limit theorem for `cauchyGeometricMean k N X` normalized by `√N / (√v * γ)`. -/
theorem tendstoInDistribution_cauchyGeometricMean [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (cauchyLogVar μ σ) : ℝ) : ℂ) * cauchyComplexParam μ σ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let γ := cauchyComplexParam μ σ; let v := cauchyLogVar μ σ; let m := cauchyBranchLog k γ
  have hv : 0 < v := cauchyLogVar_pos μ hσ
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hexp_m : Complex.exp m = γ := exp_cauchyBranchLog k hγ_ne
  let b : ℕ → ℝ := fun N ↦ if N = 0 then 1 else Real.sqrt (N : ℝ) / Real.sqrt v
  let L : ℕ → Ω → ℂ := fun N ω ↦
    if N = 0 then m else (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)
  have hb_pos (N : ℕ) : 0 < b N := by
    dsimp [b]; split_ifs with hN
    · exact zero_lt_one
    · exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)))
        (Real.sqrt_pos.mpr hv)
  have hb_top : Tendsto b atTop atTop :=
    (Tendsto.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr hv))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr' <| by
      filter_upwards [eventually_ne_atTop 0] with N hN; simp [b, hN, div_eq_inv_mul]
  have hconv := (tendstoInDistribution_sampleMean_cauchyBranchLog μ hσ k hindep hlaw).congr
    (Y := fun N ω ↦ (b N : ℂ) * (L N ω - m)) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [b, L, m, v, γ]; by_cases hN : N = 0 <;> simp [hN]) Filter.EventuallyEq.rfl
  have hdelta := tendstoInDistribution_holomorphic_delta hb_pos hb_top isOpen_univ (mem_univ m)
    Complex.differentiable_exp.differentiableOn Complex.continuous_exp.measurable hconv
  refine (hdelta.continuous_comp (g := fun w : ℂ ↦ γ⁻¹ * w) (continuous_const_mul γ⁻¹)).congr
    (fun N ↦ ?_) (Filter.Eventually.of_forall fun z ↦ ?_)
  · by_cases hN : N = 0
    · subst hN; exact Filter.Eventually.of_forall fun ω ↦ by simp [b, L]
    · filter_upwards [ae_all_iff.mpr fun j ↦ ae_ne_of_hasLaw_cauchyMeasure μ hσ (hlaw j) 0]
        with ω hω
      dsimp only [Function.comp_apply, b, L]
      rw [ite_eq_right_iff.mpr fun h ↦ (hN h).elim, ite_eq_right_iff.mpr fun h ↦ (hN h).elim,
        hexp_m, ← cauchyGeometricMean_eq_exp_mean_log k N X (fun j _ ↦ hω j)]
      have hv_ne : (Real.sqrt (cauchyLogVar μ σ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hv)
      dsimp only [γ, v]; push_cast; field_simp [hγ_ne, hv_ne]
  · dsimp only [Function.comp_apply, id_eq]
    rw [Complex.deriv_exp, hexp_m, inv_mul_cancel_left₀ hγ_ne]

/-- Modulus-denominated CLT for `cauchyGeometricMean` normalized by `√N / (√v * ‖γ‖)`. -/
theorem tendstoInDistribution_cauchyGeometricMean_norm [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (cauchyLogVar μ σ) * ‖cauchyComplexParam μ σ‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let γ := cauchyComplexParam μ σ
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hnorm_ne : (‖γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne)
  have hu : ‖γ / (‖γ‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hγ_ne)]
  refine (tendstoInDistribution_mul_unit_stdComplexGaussianMeasure hu
    (tendstoInDistribution_cauchyGeometricMean μ hσ k hindep hlaw)).congr
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  have hv_ne : (Real.sqrt (cauchyLogVar μ σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (cauchyLogVar_pos μ hσ))
  dsimp only [γ] at hγ_ne hnorm_ne ⊢; push_cast; field_simp [hγ_ne, hnorm_ne, hv_ne]

/-! ### 2. Sample Log-Variance Positivity, Expectations, and Consistency -/

private lemma aemeasurable_of_fin_dep {α : Type*} [MeasurableSpace α] (N : ℕ)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {F : (ℕ → Ω → ℝ) → Ω → α}
    (hmeas : ∀ Y : ℕ → Ω → ℝ, (∀ j < N, Measurable (Y j)) → Measurable (F Y))
    (hcongr : ∀ {Y Z : ℕ → Ω → ℝ} {ω : Ω}, (∀ j, Y j ω = Z j ω) → F Y ω = F Z ω) :
    AEMeasurable (F X) P := by
  refine (hmeas (fun j ↦ (hlaw j).aemeasurable.mk (X j))
    fun j _ ↦ (hlaw j).aemeasurable.measurable_mk).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk] with ω hω
  exact hcongr fun j ↦ (hω j).symm

private lemma aemeasurable_cauchyGeometricMean_of_hasLaw (N : ℕ)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    AEMeasurable (cauchyGeometricMean k N X) P :=
  aemeasurable_of_fin_dep μ hσ N hlaw (fun _ hY ↦ measurable_cauchyGeometricMean k N hY)
    fun h ↦ by simp only [cauchyGeometricMean_apply, h]

private lemma aemeasurable_cauchySampleLogVar_of_hasLaw (N : ℕ)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    AEMeasurable (cauchySampleLogVar k N X) P :=
  aemeasurable_of_fin_dep μ hσ N hlaw (fun _ hY ↦ measurable_cauchySampleLogVar k N hY)
    fun h ↦ by simp only [cauchySampleLogVar_apply, h]

private lemma aemeasurable_cauchySampleLogVarCorrected_of_hasLaw (N : ℕ)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    AEMeasurable (cauchySampleLogVarCorrected k N X) P :=
  aemeasurable_of_fin_dep μ hσ N hlaw (fun _ hY ↦ measurable_cauchySampleLogVarCorrected k N hY)
    fun h ↦ by simp only [cauchySampleLogVarCorrected_apply, h]

/-- Almost surely, `cauchyGeometricMean k N X ω ≠ 0` when each `X_j ~ C(μ, σ)` (`0 < σ`). -/
theorem ae_cauchyGeometricMean_ne_zero (N : ℕ)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, cauchyGeometricMean k N X ω ≠ 0 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_ne_of_hasLaw_cauchyMeasure μ hσ (hlaw j) 0] with ω hω
  rw [cauchyGeometricMean_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    cauchyBranchPow_ne_zero k (Complex.ofReal_ne_zero.mpr (hω j)) ((N : ℝ)⁻¹)

private lemma ae_ne_pair_of_iIndepFun_cauchy [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, X 0 ω ≠ X 1 ω := by
  let ν : Measure ℝ := cauchyMeasure μ ⟨σ, hσ.le⟩
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure μ ⟨σ, hσ.le⟩
  have hprod : HasLaw (fun ω ↦ (X 0 ω, X 1 ω)) (ν.prod ν) P :=
    (hindep.indepFun (by decide : (0 : ℕ) ≠ 1)).hasLaw_prod (hlaw 0) (hlaw 1)
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff, show {ω : Ω | ¬ X 0 ω ≠ X 1 ω} = (fun ω ↦ (X 0 ω, X 1 ω)) ⁻¹' {p | p.1 = p.2} by
    ext; simp, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hdiag, hprod.map_eq,
    Measure.prod_apply hdiag]
  have hslice (x : ℝ) : ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y : ℝ | ¬ y ≠ x} by ext y; simp [eq_comm],
      ← ae_iff]
    exact ae_ne_of_hasLaw_cauchyMeasure μ hσ HasLaw.id x
  simp_rw [hslice]; simp

/-- For `2 ≤ N`, `cauchySampleLogVarCorrected k N X` is almost surely strictly positive. -/
theorem ae_cauchySampleLogVarCorrected_pos {N : ℕ} (hN : 2 ≤ N) [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, 0 < cauchySampleLogVarCorrected k N X ω := by
  filter_upwards [ae_ne_of_hasLaw_cauchyMeasure μ hσ (hlaw 0) 0,
    ae_ne_of_hasLaw_cauchyMeasure μ hσ (hlaw 1) 0,
    ae_ne_pair_of_iIndepFun_cauchy μ hσ hindep hlaw] with ω h0 h1 hne
  rw [cauchySampleLogVarCorrected_apply]
  refine mul_pos (inv_pos.mpr (sub_one_pos_of_two_le hN)) (lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hsum ↦ ?_)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum.symm
  have hz0 := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (hzero 0 (Finset.mem_range.mpr (by omega)))))
  have hz1 := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (hzero 1 (Finset.mem_range.mpr (by omega)))))
  have hexp := congrArg Complex.exp (hz0.trans hz1.symm)
  rw [exp_cauchyBranchLog k (Complex.ofReal_ne_zero.mpr h0),
    exp_cauchyBranchLog k (Complex.ofReal_ne_zero.mpr h1)] at hexp
  exact hne (Complex.ofReal_injective hexp)

/-- For `2 ≤ N`, `cauchySampleLogVar k N X` is almost surely strictly positive. -/
theorem ae_cauchySampleLogVar_pos {N : ℕ} (hN : 2 ≤ N) [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, 0 < cauchySampleLogVar k N X ω := by
  filter_upwards [ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw] with ω hpos
  rw [cauchySampleLogVar_eq_corrected_add hN k X ω]
  exact add_pos_of_pos_of_nonneg hpos
    (mul_nonneg (inv_nonneg.mpr (sub_one_pos_of_two_le hN).le) (sq_nonneg _))

private lemma integral_norm_sq_cauchyBranchLog [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : HasLaw Y (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, ‖cauchyBranchLog k (Y ω : ℂ)‖ ^ 2 ∂P =
      cauchyLogVar μ σ + ‖cauchyBranchLog k (cauchyComplexParam μ σ)‖ ^ 2 := by
  have hcv := complexVar_eq_sub (memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hY)
  rw [cauchy_branchLog_variance μ hσ k hY, cauchy_branchLog_expectation μ hσ k hY] at hcv; linarith

private lemma integral_norm_sq_sampleMean_cauchyBranchLog {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure P] (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 ∂P =
      cauchyLogVar μ σ / (N : ℝ) + ‖cauchyBranchLog k (cauchyComplexParam μ σ)‖ ^ 2 := by
  let Z : ℕ → Ω → ℂ := fun j ω ↦ cauchyBranchLog k (X j ω : ℂ)
  let M : Ω → ℂ := fun ω ↦ (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, Z j ω
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ_Lp (j : ℕ) : MemLp (Z j) 2 P :=
    memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hlaw j)
  have hM_Lp : MemLp M 2 P := (memLp_sum_range N hZ_Lp).const_mul ((N : ℂ)⁻¹)
  have hM_mean : ∫ ω, M ω ∂P = cauchyBranchLog k (cauchyComplexParam μ σ) := by
    dsimp [M]; rw [integral_const_mul,
      (integrable_and_integral_sum_range N fun j ↦ (hZ_Lp j).integrable one_le_two).2]
    simp_rw [Z, fun j ↦ cauchy_branchLog_expectation μ hσ k (hlaw j), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hindZ : iIndepFun Z P := hindep.comp (fun _ x ↦ cauchyBranchLog k (x : ℂ))
    (fun _ ↦ (measurable_cauchyBranchLog k).comp Complex.continuous_ofReal.measurable)
  have hvar_coord (L : ℂ →L[ℝ] ℝ) : Var[fun ω ↦ L (M ω); P] =
      ((N : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range N, Var[fun ω ↦ L (Z j ω); P] := by
    rw [show (fun ω ↦ L (M ω)) = fun ω ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, L (Z j ω) by
      ext ω; dsimp [M]; rw [show (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, Z j ω =
        (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, Z j ω by simp [Complex.real_smul], map_smul, map_sum,
        smul_eq_mul],
      variance_const_mul, variance_finset_sum_of_pairwise_indepFun (U := fun j ω ↦ L (Z j ω))
        (fun j _ ↦ L.comp_memLp' (hZ_Lp j))
        (fun hij ↦ (hindZ.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)).indepFun hij)]
  have hcv_split (W : Ω → ℂ) (hW : MemLp W 2 P) : complexVar P W =
      Var[fun ω ↦ Complex.reCLM (W ω); P] + Var[fun ω ↦ Complex.imCLM (W ω); P] := by
    have hWr : MemLp (fun ω ↦ Complex.reCLM (W ω)) 2 P := Complex.reCLM.comp_memLp' hW
    have hWi : MemLp (fun ω ↦ Complex.imCLM (W ω)) 2 P := Complex.imCLM.comp_memLp' hW
    have hintW := hW.integrable one_le_two
    have h1 : Integrable (fun ω ↦ (Complex.reCLM (W ω) - ∫ x, Complex.reCLM (W x) ∂P) ^ 2) P :=
      (hWr.sub (memLp_const _)).integrable_sq
    have h2 : Integrable (fun ω ↦ (Complex.imCLM (W ω) - ∫ x, Complex.imCLM (W x) ∂P) ^ 2) P :=
      (hWi.sub (memLp_const _)).integrable_sq
    have hmr : (∫ ω', W ω' ∂P).re = ∫ x, (W x).re ∂P := (integral_re hintW).symm
    have hmi : (∫ ω', W ω' ∂P).im = ∫ x, (W x).im ∂P := (integral_im hintW).symm
    rw [complexVar_def, variance_eq_integral hWr.aemeasurable,
      variance_eq_integral hWi.aemeasurable, ← integral_add h1 h2]
    congr 1; ext ω; simp [Complex.sq_norm, Complex.normSq_apply, hmr, hmi, ← pow_two]
  have hcv_M : complexVar P M = cauchyLogVar μ σ / (N : ℝ) := by
    rw [hcv_split M hM_Lp, hvar_coord Complex.reCLM, hvar_coord Complex.imCLM, ← mul_add,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦
        (hcv_split (Z j) (hZ_Lp j)).symm.trans (cauchy_branchLog_variance μ hσ k (hlaw j)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_ne]
  have hsub := complexVar_eq_sub hM_Lp; rw [hcv_M, hM_mean] at hsub; linarith

/-- Exact finite-sample expectation and `O(N⁻¹)` bias of `cauchySampleLogVar k N X` (`2 ≤ N`). -/
theorem cauchySampleLogVar_expectation {N : ℕ} (hN : 2 ≤ N) [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchySampleLogVar k N X ω ∂P = cauchyLogVar μ σ +
      (cauchyLogVar μ σ + (N : ℝ) * ‖cauchyBranchLog k (cauchyComplexParam μ σ)‖ ^ 2) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hZ (j : ℕ) := memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hlaw j)
  have hsum := integrable_and_integral_sum_range N fun j ↦ (hZ j).norm.integrable_sq
  have hM := (memLp_sum_range N hZ).const_mul ((N : ℂ)⁻¹)
  rw [cauchySampleLogVar_def, integral_sub (hsum.1.const_mul _) hM.norm.integrable_sq,
    integral_const_mul, hsum.2,
    integral_norm_sq_sampleMean_cauchyBranchLog μ hσ k (by omega) hindep hlaw]
  simp_rw [fun j ↦ integral_norm_sq_cauchyBranchLog μ hσ k (hlaw j), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), (sub_one_pos_of_two_le hN).ne']; ring

/-- Exact unbiasedness of `cauchySampleLogVarCorrected k N X` (`2 ≤ N`). -/
theorem cauchySampleLogVarCorrected_expectation {N : ℕ} (hN : 2 ≤ N) [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchySampleLogVarCorrected k N X ω ∂P = cauchyLogVar μ σ := by
  have hZ (j : ℕ) := memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hlaw j)
  have hsum := integrable_and_integral_sum_range N fun j ↦ (hZ j).norm.integrable_sq
  have hM := (memLp_sum_range N hZ).const_mul ((N : ℂ)⁻¹)
  have hpt : cauchySampleLogVarCorrected k N X = fun ω ↦ cauchySampleLogVar k N X ω -
      ((N : ℝ) - 1)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 := by
    ext ω; linarith [cauchySampleLogVar_eq_corrected_add hN k X ω]
  have hint_V : Integrable (cauchySampleLogVar k N X) P := by
    rw [cauchySampleLogVar_def]; exact (hsum.1.const_mul _).sub hM.norm.integrable_sq
  rw [hpt, integral_sub hint_V (hM.norm.integrable_sq.const_mul _),
    cauchySampleLogVar_expectation μ hσ k hN hindep hlaw, integral_const_mul,
    integral_norm_sq_sampleMean_cauchyBranchLog μ hσ k (by omega) hindep hlaw]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), (sub_one_pos_of_two_le hN).ne']; ring

private lemma slln_comp_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {φ : ℝ → E} (hφ : Measurable φ) (hint : Integrable (fun ω ↦ φ (X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, φ (X j ω))
      atTop (𝓝 (∫ ω, φ (X 0 ω) ∂P)) :=
  ProbabilityTheory.strong_law_ae (fun j ω ↦ φ (X j ω)) hint
    (fun _ _ hij ↦ (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)).indepFun hij)
    (fun j ↦ identDistrib_of_hasLaw (hlaw j) (hlaw 0) hφ)

private lemma sampleMean_cauchyBranchLog_tendsto_ae [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ))
      atTop (𝓝 (cauchyBranchLog k (cauchyComplexParam μ σ))) := by
  have hslln := slln_comp_cauchy μ hσ hindep hlaw (φ := fun x : ℝ ↦ cauchyBranchLog k (x : ℂ))
    ((measurable_cauchyBranchLog k).comp Complex.continuous_ofReal.measurable)
    ((memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hlaw 0)).integrable one_le_two)
  rw [cauchy_branchLog_expectation μ hσ k (hlaw 0)] at hslln
  filter_upwards [hslln] with ω hω; exact hω.congr fun N ↦ by simp [Complex.real_smul]

/-- Strong consistency of `cauchyGeometricMean k N X` converging a.s. to `cauchyComplexParam`. -/
theorem cauchyGeometricMean_tendsto_ae [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ cauchyGeometricMean k N X ω)
      atTop (𝓝 (cauchyComplexParam μ σ)) := by
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_ne_of_hasLaw_cauchyMeasure μ hσ (hlaw j) 0,
    sampleMean_cauchyBranchLog_tendsto_ae μ hσ k hindep hlaw] with ω hne hlim
  have hexp := (Complex.continuous_exp.tendsto _).comp hlim
  rw [exp_cauchyBranchLog k (cauchyComplexParam_ne_zero hσ)] at hexp
  exact hexp.congr fun N ↦ (cauchyGeometricMean_eq_exp_mean_log k N X fun j _ ↦ hne j).symm

/-- Weak consistency of `cauchyGeometricMean k N X` converging in measure. -/
theorem cauchyGeometricMean_tendstoInMeasure [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInMeasure P (fun N ↦ cauchyGeometricMean k N X) atTop
      (fun _ ↦ cauchyComplexParam μ σ) :=
  tendstoInMeasure_of_tendsto_ae
    (fun N ↦ (aemeasurable_cauchyGeometricMean_of_hasLaw μ hσ k N hlaw).aestronglyMeasurable)
    (cauchyGeometricMean_tendsto_ae μ hσ k hindep hlaw)

/-- Strong consistency of `cauchySampleLogVar k N X` converging a.s. to `cauchyLogVar μ σ`. -/
theorem cauchySampleLogVar_tendsto_ae [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ cauchySampleLogVar k N X ω) atTop (𝓝 (cauchyLogVar μ σ)) := by
  have hsllnY := slln_comp_cauchy μ hσ hindep hlaw
    (φ := fun x : ℝ ↦ ‖cauchyBranchLog k (x : ℂ)‖ ^ 2)
    ((continuous_norm.measurable.comp
      ((measurable_cauchyBranchLog k).comp Complex.continuous_ofReal.measurable)).pow_const 2)
    ((memLp_cauchyBranchLog μ hσ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hlaw 0)).norm.integrable_sq)
  rw [integral_norm_sq_cauchyBranchLog μ hσ k (hlaw 0)] at hsllnY
  have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    rw [sub_zero, inv_one] at hinv; refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), (sub_one_pos_of_two_le hN).ne']
  filter_upwards [hsllnY, sampleMean_cauchyBranchLog_tendsto_ae μ hσ k hindep hlaw] with ω hY hM
  have hcomb := (hratio.mul hY).sub (((continuous_norm.tendsto _).comp hM).pow 2)
  rw [one_mul, add_sub_cancel_right] at hcomb; refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  dsimp only [Function.comp_apply, smul_eq_mul]; rw [cauchySampleLogVar_apply]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), (sub_one_pos_of_two_le hN).ne']

/-- Weak consistency of `cauchySampleLogVar k N X` converging in measure to `cauchyLogVar μ σ`. -/
theorem cauchySampleLogVar_tendstoInMeasure [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInMeasure P (fun N ↦ cauchySampleLogVar k N X) atTop (fun _ ↦ cauchyLogVar μ σ) :=
  tendstoInMeasure_of_tendsto_ae
    (fun N ↦ (aemeasurable_cauchySampleLogVar_of_hasLaw μ hσ k N hlaw).aestronglyMeasurable)
    (cauchySampleLogVar_tendsto_ae μ hσ k hindep hlaw)

/-- Strong consistency of `cauchySampleLogVarCorrected k N X` converging a.s. to `cauchyLogVar`. -/
theorem cauchySampleLogVarCorrected_tendsto_ae [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ cauchySampleLogVarCorrected k N X ω)
      atTop (𝓝 (cauchyLogVar μ σ)) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [cauchySampleLogVar_tendsto_ae μ hσ k hindep hlaw,
    sampleMean_cauchyBranchLog_tendsto_ae μ hσ k hindep hlaw] with ω hV hM
  have hrem := hinv.mul (((continuous_norm.tendsto _).comp hM).pow 2); rw [zero_mul] at hrem
  have hsub := hV.sub hrem; rw [sub_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  dsimp only [Function.comp_apply]; linarith [cauchySampleLogVar_eq_corrected_add hN k X ω]

/-- Weak consistency of `cauchySampleLogVarCorrected k N X` converging in measure. -/
theorem cauchySampleLogVarCorrected_tendstoInMeasure [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInMeasure P (fun N ↦ cauchySampleLogVarCorrected k N X) atTop
      (fun _ ↦ cauchyLogVar μ σ) :=
  tendstoInMeasure_of_tendsto_ae (fun N ↦
    (aemeasurable_cauchySampleLogVarCorrected_of_hasLaw μ hσ k N hlaw).aestronglyMeasurable)
    (cauchySampleLogVarCorrected_tendsto_ae μ hσ k hindep hlaw)

/-! ### 3. Studentized Central Limit Theorems -/

private lemma studentized_clt_of_map [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hφ0 : ∀ {z : ℂ}, z ≠ 0 → φ z ≠ 0)
    (hU : TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (cauchyLogVar μ σ) : ℝ) : ℂ) * φ (cauchyComplexParam μ σ))) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {S : ℕ → Ω → ℝ} (hS_meas : ∀ N, AEMeasurable (S N) P)
    (hS_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (cauchyLogVar μ σ)))
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (S N ω) : ℝ) : ℂ) * φ (cauchyGeometricMean k N X ω))) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  refine studentized_clt_gen
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (cauchyLogVar_pos μ hσ)))
      (hφ0 (cauchyComplexParam_ne_zero hσ))) hU
    (fun N ↦ aemeasurable_cauchyGeometricMean_of_hasLaw μ hσ k N hlaw)
    (fun N ↦ ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp_aemeasurable
      (hS_meas N)).mul (hφ.measurable.comp_aemeasurable
        (aemeasurable_cauchyGeometricMean_of_hasLaw μ hσ k N hlaw))) ?_ fun {N} hN ↦ ?_
  · filter_upwards [hS_ae, cauchyGeometricMean_tendsto_ae μ hσ k hindep hlaw] with ω hSω hGω
    exact (((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto _).comp hSω).mul
      ((hφ.tendsto _).comp hGω)
  · filter_upwards [hS_pos hN, ae_cauchyGeometricMean_ne_zero μ hσ k N hlaw] with ω hS0 hG0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hS0)) (hφ0 hG0)

private lemma studentized_norm_clt_of_estimator [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {S : ℕ → Ω → ℝ} (hS_meas : ∀ N, AEMeasurable (S N) P)
    (hS_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (cauchyLogVar μ σ)))
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  (studentized_clt_of_map μ hσ k hindep hlaw (Complex.continuous_ofReal.comp continuous_norm)
    (fun hz ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    ((tendstoInDistribution_cauchyGeometricMean_norm μ hσ k hindep hlaw).congr
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Complex.ofReal_mul])
      Filter.EventuallyEq.rfl) hS_meas hS_ae hS_pos).congr
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Complex.ofReal_mul])
    Filter.EventuallyEq.rfl

/-- Studentized central limit theorem for `cauchyGeometricMean` via `cauchySampleLogVar`. -/
theorem tendstoInDistribution_studentized_cauchyGeometricMean [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (cauchySampleLogVar k N X ω) : ℝ) : ℂ) * cauchyGeometricMean k N X ω)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  studentized_clt_of_map μ hσ k hindep hlaw continuous_id id
    (tendstoInDistribution_cauchyGeometricMean μ hσ k hindep hlaw)
    (fun N ↦ aemeasurable_cauchySampleLogVar_of_hasLaw μ hσ k N hlaw)
    (cauchySampleLogVar_tendsto_ae μ hσ k hindep hlaw)
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw)

/-- Studentized CLT for `cauchyGeometricMean` via `cauchySampleLogVarCorrected`. -/
theorem tendstoInDistribution_studentized_cauchyGeometricMean_corrected [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (cauchySampleLogVarCorrected k N X ω) : ℝ) : ℂ) * cauchyGeometricMean k N X ω)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  studentized_clt_of_map μ hσ k hindep hlaw continuous_id id
    (tendstoInDistribution_cauchyGeometricMean μ hσ k hindep hlaw)
    (fun N ↦ aemeasurable_cauchySampleLogVarCorrected_of_hasLaw μ hσ k N hlaw)
    (cauchySampleLogVarCorrected_tendsto_ae μ hσ k hindep hlaw)
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw)

/-- Modulus-studentized central limit theorem for `cauchyGeometricMean` via `cauchySampleLogVar`. -/
theorem tendstoInDistribution_studentized_cauchyGeometricMean_norm [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (cauchySampleLogVar k N X ω) * ‖cauchyGeometricMean k N X ω‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  studentized_norm_clt_of_estimator μ hσ k hindep hlaw
    (fun N ↦ aemeasurable_cauchySampleLogVar_of_hasLaw μ hσ k N hlaw)
    (cauchySampleLogVar_tendsto_ae μ hσ k hindep hlaw)
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw)

/-- Modulus-studentized CLT for `cauchyGeometricMean` via `cauchySampleLogVarCorrected`. -/
theorem tendstoInDistribution_studentized_cauchyGeometricMean_norm_corrected
    [IsProbabilityMeasure P] (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (cauchySampleLogVarCorrected k N X ω) *
        ‖cauchyGeometricMean k N X ω‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  studentized_norm_clt_of_estimator μ hσ k hindep hlaw
    (fun N ↦ aemeasurable_cauchySampleLogVarCorrected_of_hasLaw μ hσ k N hlaw)
    (cauchySampleLogVarCorrected_tendsto_ae μ hσ k hindep hlaw)
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw)

/-! ### 4. Asymptotic Confidence Disc, Confidence Square, and Coordinate Intervals -/

private lemma tendsto_measureReal_congr_estimator
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {S : ℕ → Ω → ℝ}
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω) {A B : ℕ → Ω → Prop} {L : ℝ}
    (hlim : Tendsto (fun N ↦ P.real {ω | A N ω}) atTop (𝓝 L))
    (heq : ∀ {N : ℕ} {ω : Ω}, 2 ≤ N → 0 < S N ω → cauchyGeometricMean k N X ω ≠ 0 →
      (A N ω ↔ B N ω)) : Tendsto (fun N ↦ P.real {ω | B N ω}) atTop (𝓝 L) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  refine measureReal_congr ?_
  filter_upwards [hS_pos hN, ae_cauchyGeometricMean_ne_zero μ hσ k N hlaw] with ω hS0 hG0
  exact heq hN hS0 hG0

private lemma tendsto_confidenceDisc_of_estimator [IsProbabilityMeasure P]
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {S : ℕ → Ω → ℝ}
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω)
    (hZ : TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      (((Real.sqrt (S N ω) : ℝ) : ℂ) * cauchyGeometricMean k N X ω)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ Metric.closedBall
      (cauchyGeometricMean k N X ω) ((Real.sqrt (S N ω) / Real.sqrt (N : ℝ)) *
        Real.sqrt (-Real.log α) * ‖cauchyGeometricMean k N X ω‖)}) atTop (𝓝 (1 - α)) := by
  refine tendsto_measureReal_congr_estimator μ hσ k hlaw hS_pos
    (tendsto_measureReal_closedBall_of_tendstoInDistribution hZ hα0 hα1) fun {N ω} hN hS0 hG0 ↦ ?_
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hden_pos : 0 < Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ :=
    mul_pos (Real.sqrt_pos.mpr hS0) (norm_pos_iff.mpr hG0)
  have hrad : (Real.sqrt (-Real.log α) * (Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖)) /
      Real.sqrt (N : ℝ) = (Real.sqrt (S N ω) / Real.sqrt (N : ℝ)) * Real.sqrt (-Real.log α) *
      ‖cauchyGeometricMean k N X ω‖ := by ring
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
    dist_comm (cauchyComplexParam μ σ), dist_eq_norm, norm_mul, norm_div, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsqrtN,
    abs_of_pos (Real.sqrt_pos.mpr hS0), div_mul_eq_mul_div, div_le_iff₀ hden_pos, ← hrad,
    le_div_iff₀' hsqrtN]

/-- Asymptotic `1 - α` confidence disc (`0 < α ≤ 1`) for `γ = μ + iσ` via `cauchySampleLogVar`. -/
theorem tendsto_measureReal_mem_confidenceDisc [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ Metric.closedBall
      (cauchyGeometricMean k N X ω) ((Real.sqrt (cauchySampleLogVar k N X ω) / Real.sqrt (N : ℝ)) *
        Real.sqrt (-Real.log α) * ‖cauchyGeometricMean k N X ω‖)}) atTop (𝓝 (1 - α)) :=
  tendsto_confidenceDisc_of_estimator μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw)
    (tendstoInDistribution_studentized_cauchyGeometricMean μ hσ k hindep hlaw) hα0 hα1

/-- Asymptotic `1 - α` confidence disc (`0 < α ≤ 1`) via `cauchySampleLogVarCorrected`. -/
theorem tendsto_measureReal_mem_confidenceDisc_corrected [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ Metric.closedBall
      (cauchyGeometricMean k N X ω) ((Real.sqrt (cauchySampleLogVarCorrected k N X ω) /
        Real.sqrt (N : ℝ)) * Real.sqrt (-Real.log α) * ‖cauchyGeometricMean k N X ω‖)})
      atTop (𝓝 (1 - α)) :=
  tendsto_confidenceDisc_of_estimator μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw)
    (tendstoInDistribution_studentized_cauchyGeometricMean_corrected μ hσ k hindep hlaw) hα0 hα1

private lemma tendsto_confidenceSquare_of_estimator [IsProbabilityMeasure P]
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {S : ℕ → Ω → ℝ}
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω)
    (hZ : TendstoInDistribution (fun (N : ℕ) ω ↦ (((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let β := (1 - Real.sqrt (1 - α)) / 2
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ confidenceSquare
      (cauchyGeometricMean k N X ω) ((Real.sqrt (S N ω) / Real.sqrt (2 * (N : ℝ))) *
        ‖cauchyGeometricMean k N X ω‖ * stdNormalUpperQuantile β)}) atTop (𝓝 (1 - α)) := by
  dsimp only
  refine tendsto_measureReal_congr_estimator μ hσ k hlaw hS_pos
    (tendsto_measureReal_confidenceSquare_of_tendstoInDistribution hZ hα0 hα1)
    fun {N ω} hN hS0 hG0 ↦ ?_
  have hrad_eq : (Real.sqrt (S N ω) / Real.sqrt (2 * (N : ℝ))) *
      ‖cauchyGeometricMean k N X ω‖ * stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) =
      (Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
        stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) := by ring
  rw [mem_confidenceSquare_iff, mem_confidenceSquare_iff, Complex.zero_re, Complex.zero_im,
    zero_sub, zero_add, hrad_eq]
  exact and_congr (studentized_coord_mem_Icc_iff hN hS0 hG0 _ Complex.reLm _)
    (studentized_coord_mem_Icc_iff hN hS0 hG0 _ Complex.imLm _)

/-- Asymptotic `1 - α` confidence square (`0 < α ≤ 1`) for `γ = μ + iσ` via `cauchySampleLogVar`. -/
theorem tendsto_measureReal_mem_confidenceSquare [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let β := (1 - Real.sqrt (1 - α)) / 2
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ confidenceSquare
      (cauchyGeometricMean k N X ω) ((Real.sqrt (cauchySampleLogVar k N X ω) /
        Real.sqrt (2 * (N : ℝ))) * ‖cauchyGeometricMean k N X ω‖ * stdNormalUpperQuantile β)})
      atTop (𝓝 (1 - α)) :=
  tendsto_confidenceSquare_of_estimator μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw)
    (tendstoInDistribution_studentized_cauchyGeometricMean_norm μ hσ k hindep hlaw) hα0 hα1

/-- Asymptotic `1 - α` confidence square (`0 < α ≤ 1`) via `cauchySampleLogVarCorrected`. -/
theorem tendsto_measureReal_mem_confidenceSquare_corrected [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let β := (1 - Real.sqrt (1 - α)) / 2
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ confidenceSquare
      (cauchyGeometricMean k N X ω) ((Real.sqrt (cauchySampleLogVarCorrected k N X ω) /
        Real.sqrt (2 * (N : ℝ))) * ‖cauchyGeometricMean k N X ω‖ * stdNormalUpperQuantile β)})
      atTop (𝓝 (1 - α)) :=
  tendsto_confidenceSquare_of_estimator μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw)
    (tendstoInDistribution_studentized_cauchyGeometricMean_norm_corrected μ hσ k hindep hlaw)
    hα0 hα1

/-- Integral-equation formulation of the asymptotic `1 - α` confidence square (`0 < α < 1`). -/
theorem tendsto_measureReal_mem_confidenceSquare_of_quantile_integral [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : (∫ x in Iic ρ, gaussianPDFReal 0 1 x) = 1 - (1 - Real.sqrt (1 - α)) / 2) :
    Tendsto (fun N : ℕ ↦ P.real {ω | cauchyComplexParam μ σ ∈ confidenceSquare
      (cauchyGeometricMean k N X ω) ((Real.sqrt (cauchySampleLogVar k N X ω) /
        Real.sqrt (2 * (N : ℝ))) * ‖cauchyGeometricMean k N X ω‖ * ρ)}) atTop (𝓝 (1 - α)) := by
  let β : ℝ := (1 - Real.sqrt (1 - α)) / 2
  have hsqrt_lt : Real.sqrt (1 - α) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
  rw [(eq_stdNormalUpperQuantile_of_integral_Iic (u := β) (by dsimp [β]; linarith)
    (by dsimp [β]; linarith [Real.sqrt_nonneg (1 - α)])).mp hρ]
  exact tendsto_measureReal_mem_confidenceSquare μ hσ k hindep hlaw hα0 hα1.le

private lemma tendsto_confidenceInterval_coord
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) {S : ℕ → Ω → ℝ}
    (hS_pos : ∀ {N : ℕ}, 2 ≤ N → ∀ᵐ ω ∂P, 0 < S N ω) (L : ℂ →ₗ[ℝ] ℝ) {α θ : ℝ}
    (hθ : L (cauchyComplexParam μ σ) = θ)
    (hlim : Tendsto (fun N : ℕ ↦ P.real {ω | L ((((Real.sqrt (N : ℝ) : ℝ) : ℂ) /
      ((Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ : ℝ) : ℂ)) *
      (cauchyGeometricMean k N X ω - cauchyComplexParam μ σ)) ∈
      Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)}) atTop (𝓝 (1 - α))) :
    Tendsto (fun N : ℕ ↦ P.real {ω | θ ∈ Icc (L (cauchyGeometricMean k N X ω) -
        (Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
          stdNormalUpperQuantile (α / 2))
      (L (cauchyGeometricMean k N X ω) + (Real.sqrt (S N ω) * ‖cauchyGeometricMean k N X ω‖ /
        Real.sqrt (2 * (N : ℝ))) * stdNormalUpperQuantile (α / 2))}) atTop (𝓝 (1 - α)) := by
  refine tendsto_measureReal_congr_estimator μ hσ k hlaw hS_pos hlim fun {N ω} hN hS0 hG0 ↦ ?_
  rw [← hθ]; exact studentized_coord_mem_Icc_iff hN hS0 hG0 _ L _

/-- Asymptotic `1 - α` confidence interval (`0 < α ≤ 1`) for `μ` via `cauchySampleLogVar`. -/
theorem tendsto_measureReal_mem_confidenceInterval_re [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | μ ∈ Icc ((cauchyGeometricMean k N X ω).re -
        (Real.sqrt (cauchySampleLogVar k N X ω) * ‖cauchyGeometricMean k N X ω‖ /
          Real.sqrt (2 * (N : ℝ))) * stdNormalUpperQuantile (α / 2))
      ((cauchyGeometricMean k N X ω).re + (Real.sqrt (cauchySampleLogVar k N X ω) *
        ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
        stdNormalUpperQuantile (α / 2))}) atTop (𝓝 (1 - α)) :=
  tendsto_confidenceInterval_coord μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw) Complex.reLm
    (cauchyComplexParam_re μ σ) (tendsto_measureReal_re_Icc_of_tendstoInDistribution
      (tendstoInDistribution_studentized_cauchyGeometricMean_norm μ hσ k hindep hlaw) hα0 hα1)

/-- Asymptotic `1 - α` confidence interval (`0 < α ≤ 1`) for `σ` via `cauchySampleLogVar`. -/
theorem tendsto_measureReal_mem_confidenceInterval_im [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | σ ∈ Icc ((cauchyGeometricMean k N X ω).im -
        (Real.sqrt (cauchySampleLogVar k N X ω) * ‖cauchyGeometricMean k N X ω‖ /
          Real.sqrt (2 * (N : ℝ))) * stdNormalUpperQuantile (α / 2))
      ((cauchyGeometricMean k N X ω).im + (Real.sqrt (cauchySampleLogVar k N X ω) *
        ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
        stdNormalUpperQuantile (α / 2))}) atTop (𝓝 (1 - α)) :=
  tendsto_confidenceInterval_coord μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVar_pos μ hσ k hN hindep hlaw) Complex.imLm
    (cauchyComplexParam_im μ σ) (tendsto_measureReal_im_Icc_of_tendstoInDistribution
      (tendstoInDistribution_studentized_cauchyGeometricMean_norm μ hσ k hindep hlaw) hα0 hα1)

/-- Asymptotic `1 - α` confidence interval for `μ` via `cauchySampleLogVarCorrected`. -/
theorem tendsto_measureReal_mem_confidenceInterval_re_corrected [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | μ ∈ Icc ((cauchyGeometricMean k N X ω).re -
        (Real.sqrt (cauchySampleLogVarCorrected k N X ω) * ‖cauchyGeometricMean k N X ω‖ /
          Real.sqrt (2 * (N : ℝ))) * stdNormalUpperQuantile (α / 2))
      ((cauchyGeometricMean k N X ω).re + (Real.sqrt (cauchySampleLogVarCorrected k N X ω) *
        ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
        stdNormalUpperQuantile (α / 2))}) atTop (𝓝 (1 - α)) :=
  tendsto_confidenceInterval_coord μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw) Complex.reLm
    (cauchyComplexParam_re μ σ) (tendsto_measureReal_re_Icc_of_tendstoInDistribution
      (tendstoInDistribution_studentized_cauchyGeometricMean_norm_corrected μ hσ k hindep hlaw)
      hα0 hα1)

/-- Asymptotic `1 - α` confidence interval for `σ` via `cauchySampleLogVarCorrected`. -/
theorem tendsto_measureReal_mem_confidenceInterval_im_corrected [IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | σ ∈ Icc ((cauchyGeometricMean k N X ω).im -
        (Real.sqrt (cauchySampleLogVarCorrected k N X ω) * ‖cauchyGeometricMean k N X ω‖ /
          Real.sqrt (2 * (N : ℝ))) * stdNormalUpperQuantile (α / 2))
      ((cauchyGeometricMean k N X ω).im + (Real.sqrt (cauchySampleLogVarCorrected k N X ω) *
        ‖cauchyGeometricMean k N X ω‖ / Real.sqrt (2 * (N : ℝ))) *
        stdNormalUpperQuantile (α / 2))}) atTop (𝓝 (1 - α)) :=
  tendsto_confidenceInterval_coord μ hσ k hlaw
    (fun hN ↦ ae_cauchySampleLogVarCorrected_pos μ hσ k hN hindep hlaw) Complex.imLm
    (cauchyComplexParam_im μ σ) (tendsto_measureReal_im_Icc_of_tendstoInDistribution
      (tendstoInDistribution_studentized_cauchyGeometricMean_norm_corrected μ hσ k hindep hlaw)
      hα0 hα1)

end StandingSample

/-! ### 5. Canonical Infinite Product i.i.d. Cauchy Sample Space -/

private lemma iid_eval_infinitePi_cauchy (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ cauchyMeasure μ ⟨σ, hσ.le⟩
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) P ∧
      ∀ j, HasLaw (fun ω : ℕ → ℝ ↦ ω j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P := by
  have : IsProbabilityMeasure (cauchyMeasure μ ⟨σ, hσ.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure μ ⟨σ, hσ.le⟩
  exact ⟨TauCeti.Probability.iIndepFun_eval_infinitePi _, fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ cauchyMeasure μ ⟨σ, hσ.le⟩) j⟩⟩

/-- Joint non-vacuity witness: an infinite i.i.d. Cauchy sequence `X_j ~ C(μ, σ)` (`0 < σ`). -/
theorem exists_iid_cauchy_sample (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), iIndepFun X P ∧ ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P := by
  have : IsProbabilityMeasure (cauchyMeasure μ ⟨σ, hσ.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure μ ⟨σ, hσ.le⟩
  exact ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ : ℕ ↦ cauchyMeasure μ ⟨σ, hσ.le⟩,
    inferInstance, fun j ω ↦ ω j, iid_eval_infinitePi_cauchy μ hσ⟩

/-- Concrete `95%` (`α = 1 / 20`) asymptotic confidence disc for `C(0, 1)` on
`Measure.infinitePi`. -/
theorem tendsto_confidenceDisc_standardCauchy_example :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ cauchyMeasure 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    Tendsto (fun N : ℕ ↦ P.real {ω | Complex.I ∈ Metric.closedBall (cauchyGeometricMean 0 N X ω)
      ((Real.sqrt (cauchySampleLogVar 0 N X ω) / Real.sqrt (N : ℝ)) *
        Real.sqrt (-Real.log (1 / 20)) * ‖cauchyGeometricMean 0 N X ω‖)}) atTop (𝓝 (19 / 20)) := by
  dsimp only
  have : IsProbabilityMeasure (cauchyMeasure 0 ⟨1, zero_lt_one.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure 0 1
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  have h19 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  rw [← hparam, ← h19]
  have hiid := iid_eval_infinitePi_cauchy 0 zero_lt_one
  exact tendsto_measureReal_mem_confidenceDisc 0 zero_lt_one 0 hiid.1 hiid.2 (by norm_num)
    (by norm_num)

end Papers.arxiv_2104_06124

end
