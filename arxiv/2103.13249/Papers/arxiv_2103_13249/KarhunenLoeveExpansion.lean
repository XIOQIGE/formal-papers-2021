module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Hassler and Mehdi Hosseinkouchack,
   "New Proofs of the Basel Problem using Stochastic Processes", arXiv:2103.13249 (v1),
   https://arxiv.org/abs/2103.13249. Original paper copyright (c) 2021 Uwe Hassler and
   Mehdi Hosseinkouchack, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerEigenfamily
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import PaperLib.Probability.Gaussian.ItoNisioConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Karhunen–Loève Expansions and Variance Series on `[0, 1]`

Formalization of the general Karhunen–Loève expansion, Itô–Nisio almost-sure
uniform sample-path convergence, `L²([0, 1])` Hilbert-basis completeness when `ker T_k = {0}`,
and Mercer diagonal variance expansion for centered quadratic-mean continuous
Gaussian processes on `[0, 1]` (`Basel13.tex`, Section 4, lines 119–143) from Uwe Hassler and
Mehdi Hosseinkouchack, *New Proofs of the Basel Problem using Stochastic Processes*
(`arXiv:2103.13249v1`).

## Main declarations

* `Papers.arxiv_2103_13249.processL2`, `Papers.arxiv_2103_13249.processL2_def`,
  `Papers.arxiv_2103_13249.coeFn_processL2`,
  `Papers.arxiv_2103_13249.inner_processL2_eq_integral`,
  `Papers.arxiv_2103_13249.inner_processL2_eq_cov`: `L²(P)` evaluation curve of a Gaussian process
  on `Set.Icc (0 : ℝ) 1`.
* `Papers.arxiv_2103_13249.processCovKernel`, `Papers.arxiv_2103_13249.processCovKernel_def`,
  `Papers.arxiv_2103_13249.processCovKernel_apply`,
  `Papers.arxiv_2103_13249.processCovKernel_eq_integral`,
  `Papers.arxiv_2103_13249.processCovKernel_eq_cov`,
  `Papers.arxiv_2103_13249.processCovKernel_symm`,
  `Papers.arxiv_2103_13249.posSemidef_processCovKernel`: continuous symmetric positive
  semidefinite second-moment / covariance kernel on `[0, 1] × [0, 1]`.
* `Papers.arxiv_2103_13249.klCoordLp`, `Papers.arxiv_2103_13249.klCoordLp_def`,
  `Papers.arxiv_2103_13249.klCoord`, `Papers.arxiv_2103_13249.klCoord_def`,
  `Papers.arxiv_2103_13249.coeFn_klCoordLp`: Karhunen–Loève `L²(P)` coordinates and random
  variables `√(λ_j) ∫₀¹ f_j(t) X(t) dt`.
* `Papers.arxiv_2103_13249.inner_processL2_klCoordLp`,
  `Papers.arxiv_2103_13249.inner_processL2_klCoordLp_eq_inv_sqrt`,
  `Papers.arxiv_2103_13249.orthonormal_klCoordLp`,
  `Papers.arxiv_2103_13249.integral_klCoord_eq_zero`,
  `Papers.arxiv_2103_13249.hasGaussianLaw_eval_and_klCoord_finset`,
  `Papers.arxiv_2103_13249.hasGaussianLaw_klCoord_finset`,
  `Papers.arxiv_2103_13249.hasLaw_klCoord`,
  `Papers.arxiv_2103_13249.iIndepFun_klCoord`: Fredholm projection identity, `L²(P)`
  orthonormality, joint Gaussianity with process evaluations, standard `N(0, 1)` marginal laws, and
  mutual independence of `Z_j`.
* `Papers.arxiv_2103_13249.hasSum_fredholm_mercer_diag_Icc`,
  `Papers.arxiv_2103_13249.tendstoUniformly_fredholm_mercer_diag_Icc`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_var`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_var`,
  `Papers.arxiv_2103_13249.norm_processL2_sub_klPartialSum_sq`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve`,
  `Papers.arxiv_2103_13249.exists_karhunenLoeve_expansion`,
  `Papers.arxiv_2103_13249.exists_karhunenLoeve_hilbertBasis_of_ker_eq_bot`: Mercer diagonal
  series `k(t, t) = ∑ f_j(t)² / λ_j`, uniform `L²(P)` and Itô–Nisio
  almost-sure uniform sample-path Karhunen–Loève series `X(t) = ∑ λ_j^{-1/2} f_j(t) Z_j`,
  general existence of a countable Karhunen–Loève expansion with spectral
  completeness on `(ker T_k)ᗮ`, and full `L²([0, 1])` Hilbert basis existence when `ker T_k = {0}`.

## Source correspondence

* Section 4 (`Basel13.tex`, lines 119–143), including `\label{KL}` (lines 123–126), the Fredholm
  integral equation `f(t) = λ ∫_0^1 k(s, t) f(s) ds` (lines 132–134), `L²([0, 1])` orthonormal
  basis completeness (`lines 135–137`), Itô–Nisio almost-sure uniform convergence (`lines 137–139`),
  and `\label{KL_var}` (lines 140–142): `Papers.arxiv_2103_13249.processL2`,
  `Papers.arxiv_2103_13249.processCovKernel`,
  `Papers.arxiv_2103_13249.posSemidef_processCovKernel`, `Papers.arxiv_2103_13249.klCoordLp`,
  `Papers.arxiv_2103_13249.klCoord`, `Papers.arxiv_2103_13249.inner_processL2_klCoordLp`,
  `Papers.arxiv_2103_13249.orthonormal_klCoordLp`,
  `Papers.arxiv_2103_13249.hasGaussianLaw_eval_and_klCoord_finset`,
  `Papers.arxiv_2103_13249.hasGaussianLaw_klCoord_finset`,
  `Papers.arxiv_2103_13249.hasLaw_klCoord`, `Papers.arxiv_2103_13249.iIndepFun_klCoord`,
  `Papers.arxiv_2103_13249.hasSum_fredholm_mercer_diag_Icc`,
  `Papers.arxiv_2103_13249.tendstoUniformly_fredholm_mercer_diag_Icc`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve_var`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_var`,
  `Papers.arxiv_2103_13249.norm_processL2_sub_klPartialSum_sq`,
  `Papers.arxiv_2103_13249.hasSum_karhunenLoeve`,
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve`,
  `Papers.arxiv_2103_13249.exists_karhunenLoeve_expansion`,
  `Papers.arxiv_2103_13249.exists_karhunenLoeve_hilbertBasis_of_ker_eq_bot`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13249

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology InnerProductSpace Complex Matrix

/-! ### `L²(P)` evaluation curves and continuous covariance kernels on `[0, 1]` -/

section ProcessKernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}

/-- The `L²(P)` evaluation curve of a Gaussian process `X : Set.Icc (0 : ℝ) 1 → Ω → ℝ`. -/
def processL2 (hX : IsGaussianProcess X P) (t : Set.Icc (0 : ℝ) 1) : Lp ℝ 2 P :=
  ((hX.hasGaussianLaw_eval t).memLp_two).toLp (X t)

/-- Definitional unfolding of `processL2`. -/
theorem processL2_def (hX : IsGaussianProcess X P) (t : Set.Icc (0 : ℝ) 1) :
    processL2 hX t = ((hX.hasGaussianLaw_eval t).memLp_two).toLp (X t) := by rfl

/-- Almost-everywhere agreement of `processL2 hX t` with `X t`. -/
theorem coeFn_processL2 (hX : IsGaussianProcess X P) (t : Set.Icc (0 : ℝ) 1) :
    ⇑(processL2 hX t) =ᵐ[P] X t := by rw [processL2]; exact MemLp.coeFn_toLp _

/-- The `L²(P)` inner product of `processL2` evaluations equals `∫ ω, X s ω * X t ω ∂P`. -/
theorem inner_processL2_eq_integral (hX : IsGaussianProcess X P) (s t : Set.Icc (0 : ℝ) 1) :
    ⟪processL2 hX s, processL2 hX t⟫_ℝ = ∫ ω, X s ω * X t ω ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_processL2 hX s, coeFn_processL2 hX t] with ω hs ht
  rw [hs, ht, RCLike.inner_apply, conj_trivial, mul_comm]

/-- For a centered Gaussian process (`∀ u, ∫ ω, X u ω ∂P = 0`), the `L²(P)` inner product of
`processL2` evaluations equals the covariance `cov[X s, X t; P]`. -/
theorem inner_processL2_eq_cov (hX : IsGaussianProcess X P)
    (hmean : ∀ u : Set.Icc (0 : ℝ) 1, ∫ ω, X u ω ∂P = 0) (s t : Set.Icc (0 : ℝ) 1) :
    ⟪processL2 hX s, processL2 hX t⟫_ℝ = cov[X s, X t; P] := by
  have := hX.isProbabilityMeasure
  rw [inner_processL2_eq_integral,
    covariance_eq_sub (hX.hasGaussianLaw_eval s).memLp_two (hX.hasGaussianLaw_eval t).memLp_two,
    hmean s, hmean t, mul_zero, sub_zero]; rfl

/-- Continuous second-moment / covariance kernel `k(s, t) = ⟪processL2 hX s, processL2 hX t⟫_ℝ` on
`[0, 1] × [0, 1]` associated with a quadratic-mean continuous Gaussian process `X`. -/
def processCovKernel (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX)) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := ⟪processL2 hX p.1, processL2 hX p.2⟫_ℝ
  continuous_toFun := (hcont.comp continuous_fst).inner (hcont.comp continuous_snd)

/-- Definitional unfolding of `processCovKernel`. -/
theorem processCovKernel_def (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX)) :
    processCovKernel hX hcont = ⟨fun p ↦ ⟪processL2 hX p.1, processL2 hX p.2⟫_ℝ,
      (hcont.comp continuous_fst).inner (hcont.comp continuous_snd)⟩ := by rfl

@[simp, grind =]
theorem processCovKernel_apply (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    processCovKernel hX hcont p = ⟪processL2 hX p.1, processL2 hX p.2⟫_ℝ := by rfl

/-- `processCovKernel` evaluates to the second-moment integral `∫ ω, X s ω * X t ω ∂P`. -/
theorem processCovKernel_eq_integral (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel hX hcont (s, t) = ∫ ω, X s ω * X t ω ∂P := inner_processL2_eq_integral hX s t

/-- For a centered Gaussian process, `processCovKernel` evaluates to `cov[X s, X t; P]`. -/
theorem processCovKernel_eq_cov (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (hmean : ∀ u : Set.Icc (0 : ℝ) 1, ∫ ω, X u ω ∂P = 0) (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel hX hcont (s, t) = cov[X s, X t; P] := inner_processL2_eq_cov hX hmean s t

/-- Symmetry of `processCovKernel`: `k(s, t) = k(t, s)`. -/
theorem processCovKernel_symm (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (s t : Set.Icc (0 : ℝ) 1) :
    processCovKernel hX hcont (s, t) = processCovKernel hX hcont (t, s) :=
  real_inner_comm (processL2 hX t) (processL2 hX s)

/-- Every finite evaluation matrix of `processCovKernel` is positive semidefinite, with quadratic
form equal to `‖∑ a, c a • processL2 hX (x a)‖ ^ 2 ≥ 0`. -/
theorem posSemidef_processCovKernel (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b ↦ processCovKernel hX hcont (x a, x b)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext a b
    simpa [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial] using
      processCovKernel_symm hX hcont (x b) (x a)
  · have hq : star c ⬝ᵥ ((Matrix.of fun a b ↦ processCovKernel hX hcont (x a, x b)) *ᵥ c) =
        ‖∑ a : Fin n, c a • processL2 hX (x a)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        conj_trivial, inner_sum, inner_smul_left, inner_smul_right, processCovKernel_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hq]; exact sq_nonneg _

end ProcessKernel

/-! ### Karhunen–Loève coordinates, Gaussian laws, independence, and expansions -/

section KarhunenLoeveHelpers

/-- Equidistant left Riemann sums of a continuous Banach-valued function `g : ℝ → E` on `[0, 1]`
converge to `∫ s in (0 : ℝ)..1, g s`. -/
theorem tendsto_unitLeftRiemannSum_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((1 : ℝ) / ((n : ℝ) + 1)) • g ((k : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, g s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (1 : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (1 : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (1 : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ s in (0 : ℝ)..1, g s =
      ∑ k ∈ Finset.range (n + 1), ∫ s in a k..a (k + 1), g s := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (1 : ℝ) = a (n + 1) by
        simp only [a, Nat.cast_add, Nat.cast_one]; exact (div_self hn1.ne').symm]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hg.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / ((n : ℝ) + 1)) • g (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), g (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), g (a k)) - ∫ s in a k..a (k + 1), g s‖ ≤
        ((1 : ℝ) / ((n : ℝ) + 1)) * (ε / 2) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) := by
      linarith [hstep k, show 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) by positivity]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ s ∈ Set.uIoc (a k) (a (k + 1)), ‖g (a k) - g s‖ ≤ ε / 2 := fun s hs ↦ by
      rw [Set.uIoc_of_le hle_ak] at hs
      have hak : a k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [a]; positivity, div_le_one_of_le₀ (by exact_mod_cast hk_lt.le) hn1.le⟩
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hak.1.trans hs.1.le, hs.2.trans (div_le_one_of_le₀ (by exact_mod_cast hk_lt) hn1.le)⟩
      have hdist : dist (a k) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        linarith [sub_le_sub_right hs.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak s hs_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * (ε / 2)) = ε / 2 by field_simp]
  exact half_lt_self hε

private def iccGridPoint (n k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨min 1 ((k : ℝ) / ((n : ℝ) + 1)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

private lemma iccGridPoint_val {n k : ℕ} (hk : k ≤ n + 1) :
    (iccGridPoint n k : ℝ) = (k : ℝ) / ((n : ℝ) + 1) :=
  min_eq_right (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))

private lemma tendsto_iccRiemannSum_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : Set.Icc (0 : ℝ) 1 → E} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((1 : ℝ) / ((n : ℝ) + 1)) • g (iccGridPoint n k)) atTop
      (𝓝 (∫ t : Set.Icc (0 : ℝ) 1, g t
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
  let gExt : ℝ → E := fun r ↦ g ⟨min 1 (max 0 r),
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hgExt_cont : Continuous gExt :=
    hg.comp (Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _)
  have hgExt_eq (t : Set.Icc (0 : ℝ) 1) : g t = gExt t.1 := by
    dsimp [gExt]; congr 1; ext; simp [max_eq_right t.2.1, min_eq_right t.2.2]
  rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one hgExt_eq]
  refine (tendsto_unitLeftRiemannSum_normed hgExt_cont).congr fun n ↦
    Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hgExt_eq (iccGridPoint n k), iccGridPoint_val (Finset.mem_range.mp hk).le]

/-- Almost-everywhere representative of a finite linear combination in `Lp ℝ 2 P`. -/
theorem lp_coeFn_finsetSum_smul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * ⇑(f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with ω hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

/-- A pointwise almost-sure limit of centered Gaussian real random variables whose variances
converge to `v ≥ 0` has law `gaussianReal 0 v.toNNReal`. -/
theorem map_eq_gaussianReal_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, P[Z_seq n] = 0)
    (hvar : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 v))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω))) :
    P.map Z = gaussianReal 0 v.toNNReal := by
  have hZ_aemeas : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG n).aemeasurable) htend
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hchar_seq (n : ℕ) :
      charFun (P.map (Z_seq n)) u = Complex.exp (-(Var[Z_seq n; P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hlaw : P.map (Z_seq n) = gaussianReal 0 (Var[Z_seq n; P]).toNNReal := by
      have h := (hG n).map_eq_gaussianReal; rwa [hmean n] at h
    rw [hlaw, charFun_gaussianReal]
    have hnn : (((Var[Z_seq n; P]).toNNReal : ℝ≥0) : ℝ) = Var[Z_seq n; P] :=
      Real.coe_toNNReal _ (variance_nonneg _ _)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hnn]; congr 1; ring
  have hchar_lim_rhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
    simp_rw [hchar_seq]; rw [charFun_gaussianReal]
    have hv_coe : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)) := by fun_prop
    have hlim := (hcont.tendsto v).comp hvar
    have hlim_eq :
        Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I - ((v.toNNReal : ℝ≥0) : ℂ) * (u : ℂ) ^ 2 / 2) =
          Complex.exp (-(v : ℂ) * (u : ℂ) ^ 2 / 2) := by
      congr 1
      have hv_c : ((v.toNNReal : ℝ≥0) : ℂ) = (v : ℂ) := by exact_mod_cast hv_coe
      rw [hv_c]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
    rwa [hlim_eq]
  have hchar_lim_lhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (P.map Z) u)) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    have hrew (n : ℕ) : charFun (P.map (Z_seq n)) u =
        ∫ ω, Complex.exp ((u : ℂ) * (Z_seq n ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hG n).aemeasurable hc.aestronglyMeasurable]
    have hrew_Z : charFun (P.map Z) u =
        ∫ ω, Complex.exp ((u : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_aemeas hc.aestronglyMeasurable]
    simp_rw [hrew, hrew_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hc.measurable.comp_aemeasurable (hG n).aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (Z_seq n ω : ℂ) * Complex.I = ((u * Z_seq n ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [htend] with ω hω using (hc.tendsto (Z ω)).comp hω
  exact tendsto_nhds_unique hchar_lim_lhs hchar_lim_rhs

private lemma map_smul_add_bochner_processL2_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (c₀ : ℝ) (t₀ : Set.Icc (0 : ℝ) 1) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    let Y : Lp ℝ 2 P := c₀ • processL2 hX t₀ +
      ∫ s : Set.Icc (0 : ℝ) 1, g s • processL2 hX s
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)
    P.map ⇑Y = gaussianReal 0 (‖Y‖ ^ 2).toNNReal := by
  intro Y
  have := hX.isProbabilityMeasure
  let w (n k : ℕ) : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) * g (iccGridPoint n k)
  let S_L2 : ℕ → Lp ℝ 2 P := fun n ↦
    c₀ • processL2 hX t₀ + ∑ k ∈ Finset.range (n + 1), w n k • processL2 hX (iccGridPoint n k)
  let S_rv : ℕ → Ω → ℝ := fun n ω ↦
    c₀ * X t₀ ω + ∑ k ∈ Finset.range (n + 1), w n k * X (iccGridPoint n k) ω
  have hlim_L2 : Tendsto S_L2 atTop (𝓝 Y) := by
    have hcont_curve : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ g s • processL2 hX s) :=
      g.continuous.smul hcont
    have hsum : Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), w n k • processL2 hX (iccGridPoint n k))
        atTop (𝓝 (∫ s : Set.Icc (0 : ℝ) 1, g s • processL2 hX s
          ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
      simpa only [w, smul_smul] using tendsto_iccRiemannSum_of_continuous hcont_curve
    exact tendsto_const_nhds.add hsum
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_seq (n : ℕ) : ⇑(S_L2 n) =ᵐ[P] S_rv n := by
    filter_upwards [Lp.coeFn_add (c₀ • processL2 hX t₀)
        (∑ k ∈ Finset.range (n + 1), w n k • processL2 hX (iccGridPoint n k)),
      Lp.coeFn_smul c₀ (processL2 hX t₀), coeFn_processL2 hX t₀,
      lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (w n)
        (fun k ↦ processL2 hX (iccGridPoint n k)),
      ae_all_iff.mpr fun k ↦ coeFn_processL2 hX (iccGridPoint n k)] with ω hadd hsmul ht₀ hs hk
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ht₀, hs]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k]
  have hG_seq (n : ℕ) : HasGaussianLaw (S_rv n) P := by
    let idx : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦ if k = 0 then t₀ else iccGridPoint n (k - 1)
    let wt : ℕ → ℝ := fun k ↦ if k = 0 then c₀ else w n (k - 1)
    have hfun : (fun ω ↦ ∑ k ∈ Finset.range (n + 2), wt k • (X ∘ idx) k ω) = S_rv n := by
      funext ω
      rw [Finset.sum_range_succ', add_comm]
      simp [S_rv, idx, wt, smul_eq_mul]
    rw [← hfun]
    exact ((hX.comp_right idx).smul wt).hasGaussianLaw_fun_sum (I := Finset.range (n + 2))
  have hmean_seq (n : ℕ) : P[S_rv n] = 0 := by
    have hint_t₀ : Integrable (fun ω ↦ c₀ * X t₀ ω) P :=
      (hX.hasGaussianLaw_eval t₀).integrable.const_mul c₀
    have hint_sum : Integrable
        (fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n k * X (iccGridPoint n k) ω) P :=
      integrable_finsetSum _ fun k _ ↦
        (hX.hasGaussianLaw_eval (iccGridPoint n k)).integrable.const_mul _
    change ∫ ω, (c₀ * X t₀ ω + ∑ k ∈ Finset.range (n + 1), w n k * X (iccGridPoint n k) ω) ∂P = 0
    rw [integral_add hint_t₀ hint_sum, integral_const_mul, hmean t₀, mul_zero, zero_add,
      integral_finsetSum _ fun k _ ↦
        (hX.hasGaussianLaw_eval (iccGridPoint n k)).integrable.const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmean _, mul_zero]
  have hvar_seq (n : ℕ) : Var[S_rv n; P] = ‖S_L2 n‖ ^ 2 := by
    rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]; simp only [sub_zero]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hcoe_seq n] with ω hω; simp [hω, pow_two]
  refine map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) (fun m ↦ hG_seq (φ m))
    (fun m ↦ hmean_seq (φ m))
    (by simp_rw [hvar_seq]; exact ((hlim_L2.comp hφ_mono.tendsto_atTop).norm).pow 2) ?_
  filter_upwards [hφ_ae, ae_all_iff.mpr fun m ↦ hcoe_seq (φ m)] with ω hω hcoe
  simpa only [hcoe] using hω

end KarhunenLoeveHelpers

section KarhunenLoeve

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ} {ι : Type*}

/-- The `j`-th Karhunen–Loève `L²(P)` coordinate
`√(λ_j) • ∫ t : Set.Icc (0 : ℝ) 1, f j t • processL2 hX t ∂μ` of a Gaussian process `X`. -/
def klCoordLp (hX : IsGaussianProcess X P) (lam : ι → ℝ)
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) : Lp ℝ 2 P :=
  √(lam j) • ∫ t : Set.Icc (0 : ℝ) 1, f j t • processL2 hX t
    ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)

/-- Definitional unfolding of `klCoordLp`. -/
theorem klCoordLp_def (hX : IsGaussianProcess X P) (lam : ι → ℝ)
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) :
    klCoordLp hX lam f j =
      √(lam j) • ∫ t : Set.Icc (0 : ℝ) 1, f j t • processL2 hX t
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by rfl

/-- The `j`-th Karhunen–Loève random variable `Z_j : Ω → ℝ`, defined as the representative of
`klCoordLp hX lam f j`. -/
def klCoord (hX : IsGaussianProcess X P) (lam : ι → ℝ)
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) : Ω → ℝ :=
  ⇑(klCoordLp hX lam f j)

/-- Definitional unfolding of `klCoord`. -/
theorem klCoord_def (hX : IsGaussianProcess X P) (lam : ι → ℝ)
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) :
    klCoord hX lam f j = ⇑(klCoordLp hX lam f j) := by rfl

@[simp, grind =]
theorem coeFn_klCoordLp (hX : IsGaussianProcess X P) (lam : ι → ℝ)
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) :
    ⇑(klCoordLp hX lam f j) = klCoord hX lam f j := by rfl

/-- Under the Fredholm integral equation `f'(t) = λ_j ∫₀¹ k(s, t) f'(s) ds` with `0 < λ_j`, the
`L²(P)` inner product `⟪processL2 hX t, klCoordLp hX lam f j⟫_ℝ` equals `(√(λ_j))⁻¹ * f' j t`. -/
theorem inner_processL2_klCoordLp_eq_inv_sqrt (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (j : ι) (t : Set.Icc (0 : ℝ) 1) :
    ⟪processL2 hX t, klCoordLp hX lam f j⟫_ℝ = (√(lam j))⁻¹ * f' j t := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have hint : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦ f j s • processL2 hX s) μ :=
    ((f j).continuous.smul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [klCoordLp_def, inner_smul_right]
  change √(lam j) *
    (innerSL ℝ (processL2 hX t)) (∫ s : Set.Icc (0 : ℝ) 1, f j s • processL2 hX s ∂μ) = _
  rw [← (innerSL ℝ (processL2 hX t)).integral_comp_comm hint]
  have hfun (s : Set.Icc (0 : ℝ) 1) :
      (innerSL ℝ (processL2 hX t)) (f j s • processL2 hX s) = K' s t * f' j s := by
    change ⟪processL2 hX t, f j s • processL2 hX s⟫_ℝ = K' s t * f' j s
    rw [inner_smul_right, real_inner_comm (processL2 hX s) (processL2 hX t),
      ← processCovKernel_apply hX hcont (s, t), hK s t, hf j s, mul_comm]
  rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g' := fun s ↦ K' s t * f' j s) hfun]
  have h_int_eq : ∫ s in (0 : ℝ)..1, K' s t * f' j s = (lam j)⁻¹ * f' j t := by
    have hlam_ne : lam j ≠ 0 := (hlam j).ne'
    have h := heig j t; field_simp [hlam_ne] at h ⊢; linarith
  rw [h_int_eq]
  have hsqrt_pos : 0 < √(lam j) := Real.sqrt_pos.mpr (hlam j)
  field_simp [hsqrt_pos.ne', (hlam j).ne']; rw [Real.sq_sqrt (hlam j).le]

/-- Under the Fredholm integral equation `f'(t) = λ_j ∫₀¹ k(s, t) f'(s) ds` with `0 < λ_j`,
`⟪processL2 hX t, klCoordLp hX lam f j⟫_ℝ = (lam j) ^ (-(1 / 2 : ℝ)) * f' j t`. -/
theorem inner_processL2_klCoordLp (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (j : ι) (t : Set.Icc (0 : ℝ) 1) :
    ⟪processL2 hX t, klCoordLp hX lam f j⟫_ℝ = (lam j) ^ (-(1 / 2 : ℝ)) * f' j t := by
  rw [inner_processL2_klCoordLp_eq_inv_sqrt hX hcont hlam hK hf heig j t,
    Real.rpow_neg (hlam j).le, ← Real.sqrt_eq_rpow]

/-- **Orthonormality of Karhunen–Loève coordinates in `L²(P)`**: if `(f j)` is orthonormal in
`L²([0, 1])` and satisfies the Fredholm equation with positive eigenvalues `lam j > 0`, then
`klCoordLp hX lam f` is orthonormal in `Lp ℝ 2 P`. -/
theorem orthonormal_klCoordLp (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s) :
    Orthonormal ℝ (klCoordLp hX lam f) := by
  classical
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  rw [orthonormal_iff_ite]; intro i j
  have hint : Integrable (fun t : Set.Icc (0 : ℝ) 1 ↦ f i t • processL2 hX t) μ :=
    ((f i).continuous.smul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [klCoordLp_def hX lam f i, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (klCoordLp hX lam f j)]
  change √(lam i) *
    (innerSL ℝ (klCoordLp hX lam f j))
      (∫ t : Set.Icc (0 : ℝ) 1, f i t • processL2 hX t ∂μ) = _
  rw [← (innerSL ℝ (klCoordLp hX lam f j)).integral_comp_comm hint]
  have hcongr (t : Set.Icc (0 : ℝ) 1) :
      (innerSL ℝ (klCoordLp hX lam f j)) (f i t • processL2 hX t) =
        (√(lam j))⁻¹ * (f i t * f j t) := by
    change ⟪klCoordLp hX lam f j, f i t • processL2 hX t⟫_ℝ = _
    rw [inner_smul_right, real_inner_comm (processL2 hX t) (klCoordLp hX lam f j),
      inner_processL2_klCoordLp_eq_inv_sqrt hX hcont hlam hK hf heig j t, ← hf j t]; ring
  simp_rw [hcongr, integral_const_mul]
  have hf_inner : ∫ t : Set.Icc (0 : ℝ) 1, f i t * f j t ∂μ = if i = j then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp horth i j, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(f i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      (f j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with t hti htj
    rw [hti, htj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hf_inner]
  split_ifs with hij
  · subst hij; field_simp [(Real.sqrt_pos.mpr (hlam i)).ne']
  · ring

/-- For a centered quadratic-mean continuous Gaussian process `X`, every `klCoord` has zero mean. -/
theorem integral_klCoord_eq_zero (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (lam : ι → ℝ) (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (j : ι) :
    ∫ ω, klCoord hX lam f j ω ∂P = 0 := by
  have := hX.isProbabilityMeasure
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneL2 : Lp ℝ 2 P := h1.toLp (fun _ ↦ (1 : ℝ))
  have hinner_one (v : Lp ℝ 2 P) : ⟪oneL2, v⟫_ℝ = ∫ ω, v ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    simp only [oneL2, RCLike.inner_apply, conj_trivial, hω, mul_one]
  rw [klCoord_def, ← hinner_one, klCoordLp_def, inner_smul_right]
  have hint : Integrable (fun t : Set.Icc (0 : ℝ) 1 ↦ f j t • processL2 hX t) μ :=
    ((f j).continuous.smul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change √(lam j) * (innerSL ℝ oneL2) (∫ t : Set.Icc (0 : ℝ) 1, f j t • processL2 hX t ∂μ) = 0
  rw [← (innerSL ℝ oneL2).integral_comp_comm hint]
  have hzero (t : Set.Icc (0 : ℝ) 1) : (innerSL ℝ oneL2) (f j t • processL2 hX t) = 0 := by
    change ⟪oneL2, f j t • processL2 hX t⟫_ℝ = 0
    rw [inner_smul_right, hinner_one, integral_congr_ae (coeFn_processL2 hX t), hmean t, mul_zero]
  simp [hzero]

/-- **Joint Gaussianity of a process evaluation with finite Karhunen–Loève coordinate tuples**:
for a centered quadratic-mean continuous Gaussian process `X`, any point `t ∈ [0, 1]`, and any
finite index set `F : Finset ι`, the combined vector `(X t, (klCoord hX lam f a)_{a ∈ F})` has a
Gaussian law under `P`. -/
theorem hasGaussianLaw_eval_and_klCoord_finset (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (lam : ι → ℝ) (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) (F : Finset ι) :
    HasGaussianLaw
      (fun ω (x : Option F) ↦ match x with
        | none => X t ω
        | some a => klCoord hX lam f a.1 ω) P := by
  classical
  have := hX.isProbabilityMeasure
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  let Z : Ω → (Option F → ℝ) := fun ω x ↦ match x with
    | none => X t ω
    | some a => klCoord hX lam f a.1 ω
  have hZ_aemeas : AEMeasurable Z P := AEMeasurable.of_eval fun x ↦ match x with
    | none => (hX.hasGaussianLaw_eval t).aemeasurable
    | some a => (Lp.memLp (klCoordLp hX lam f a.1)).aestronglyMeasurable.aemeasurable
  refine ⟨hZ_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c₀ : ℝ := L (Pi.single none (1 : ℝ))
  let c : F → ℝ := fun a ↦ L (Pi.single (some a) (1 : ℝ))
  have hL_eq (x : Option F → ℝ) : L x = c₀ * x none + ∑ a : F, c a * x (some a) := by
    have hx : x = ∑ o : Option F, x o • Pi.single o (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    rw [Fintype.sum_option]
    congr 1
    · rw [map_smul, smul_eq_mul, mul_comm]
    · exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ∑ a : F, (c a * √(lam a.1)) • f a.1
  let Y : Lp ℝ 2 P := c₀ • processL2 hX t + ∫ s : Set.Icc (0 : ℝ) 1, g s • processL2 hX s ∂μ
  have hY_eq : Y = c₀ • processL2 hX t + ∑ a : F, c a • klCoordLp hX lam f a.1 := by
    have hint_a (a : F) : Integrable
        (fun s : Set.Icc (0 : ℝ) 1 ↦ ((c a * √(lam a.1)) * f a.1 s) • processL2 hX s) μ :=
      ((continuous_const.mul (f a.1).continuous).smul hcont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_exp : (fun s : Set.Icc (0 : ℝ) 1 ↦ g s • processL2 hX s) =
        fun s ↦ ∑ a : F, ((c a * √(lam a.1)) * f a.1 s) • processL2 hX s := by
      funext s; simp [g, Finset.sum_smul]
    dsimp only [Y]; congr 1
    rw [hg_exp, integral_finsetSum _ fun a _ ↦ hint_a a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (fun s : Set.Icc (0 : ℝ) 1 ↦ ((c a * √(lam a.1)) * f a.1 s) • processL2 hX s) =
      fun s ↦ (c a * √(lam a.1)) • (f a.1 s • processL2 hX s) by funext s; rw [smul_smul],
      integral_smul, klCoordLp_def, smul_smul]
  have hLZ_ae : L ∘ Z =ᵐ[P] ⇑Y := by
    rw [hY_eq]
    filter_upwards [Lp.coeFn_add (c₀ • processL2 hX t) (∑ a : F, c a • klCoordLp hX lam f a.1),
      Lp.coeFn_smul c₀ (processL2 hX t), coeFn_processL2 hX t,
      lp_coeFn_finsetSum_smul (Finset.univ : Finset F) c
        (fun a ↦ klCoordLp hX lam f a.1)] with ω hadd hsmul ht hsum
    simp only [Function.comp_apply, Z, hL_eq, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      ht, hsum, coeFn_klCoordLp]
  refine ⟨0, (‖Y‖ ^ 2).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hZ_aemeas,
    Measure.map_congr hLZ_ae]
  exact map_smul_add_bochner_processL2_eq_gaussianReal hX hcont hmean c₀ t g

/-- **Joint Gaussianity of finite Karhunen–Loève coordinate tuples**: for a centered quadratic-mean
continuous Gaussian process `X`, every finite tuple `fun ω (a : F) ↦ klCoord hX lam f a ω`
has a Gaussian law under `P`. -/
theorem hasGaussianLaw_klCoord_finset (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (lam : ι → ℝ) (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (F : Finset ι) :
    HasGaussianLaw (fun ω (a : F) ↦ klCoord hX lam f a.1 ω) P := by
  have hG := hasGaussianLaw_eval_and_klCoord_finset hX hcont hmean lam f
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ F
  have hmeas : AEMeasurable (fun ω (a : F) ↦ klCoord hX lam f a.1 ω) P :=
    AEMeasurable.of_eval fun a ↦
      (Lp.memLp (klCoordLp hX lam f a.1)).aestronglyMeasurable.aemeasurable
  let proj : (Option F → ℝ) →L[ℝ] (F → ℝ) :=
    { toLinearMap := ⟨⟨fun x a ↦ x (some a), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      cont := continuous_pi fun a ↦ continuous_apply (some a) }
  refine ⟨hmeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  have hcomp :
      (L ∘ fun ω (a : F) ↦ klCoord hX lam f a.1 ω) =
        (L.comp proj) ∘ (fun ω (x : Option F) ↦ match x with
          | none => X ⟨0, left_mem_Icc.mpr zero_le_one⟩ ω
          | some a => klCoord hX lam f a.1 ω) := rfl
  have hmap : Measure.map (⇑L) (Measure.map (fun ω (a : F) ↦ klCoord hX lam f a.1 ω) P) =
      Measure.map (⇑(L.comp proj)) (Measure.map (fun ω (x : Option F) ↦ match x with
        | none => X ⟨0, left_mem_Icc.mpr zero_le_one⟩ ω
        | some a => klCoord hX lam f a.1 ω) P) := by
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmeas, hcomp,
      ← AEMeasurable.map_map_of_aemeasurable (L.comp proj).continuous.measurable.aemeasurable
        hG.aemeasurable]
  exact ⟨_, _, hmap.trans (hG.isGaussian_map.map_eq_gaussianReal (L.comp proj))⟩

/-- **Standard normal marginal law of Karhunen–Loève coordinates**: for a centered quadratic-mean
continuous Gaussian process `X` with orthonormal eigenfunctions satisfying the Fredholm equation,
each `klCoord hX lam f j` has law `gaussianReal 0 1` under `P`. -/
theorem hasLaw_klCoord (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s) (j : ι) :
    HasLaw (klCoord hX lam f j) (gaussianReal 0 1) P := by
  have := hX.isProbabilityMeasure
  have horth_kl := orthonormal_klCoordLp hX hcont hlam hK hf horth heig
  have hG : HasGaussianLaw (klCoord hX lam f j) P :=
    (hasGaussianLaw_klCoord_finset hX hcont hmean lam f {j}).map
      (ContinuousLinearMap.proj (R := ℝ) (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ι)))
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_klCoord_eq_zero hX hcont hmean lam f j]
  have hvar : Var[klCoord hX lam f j; P] = 1 := by
    rw [variance_eq_integral hG.aemeasurable, integral_klCoord_eq_zero hX hcont hmean lam f j]
    simp only [sub_zero]
    have hnorm : ‖klCoordLp hX lam f j‖ ^ 2 = 1 := by rw [horth_kl.1 j, one_pow]
    rw [← hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, coeFn_klCoordLp, pow_two]
  rw [hvar, Real.toNNReal_one]

/-- **Mutual independence of Karhunen–Loève coordinates**: for a centered quadratic-mean continuous
Gaussian process `X` with orthonormal Fredholm eigenfunctions, the family `klCoord hX lam f`
is mutually independent (`iIndepFun`) under `P`. -/
theorem iIndepFun_klCoord (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s) :
    iIndepFun (klCoord hX lam f) P := by
  have := hX.isProbabilityMeasure
  have horth_kl := orthonormal_klCoordLp hX hcont hlam hK hf horth heig
  rw [iIndepFun_iff_finset]; intro F
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero
    (hasGaussianLaw_klCoord_finset hX hcont hmean lam f F) fun a b hab ↦ ?_
  have hmem_a : MemLp (klCoord hX lam f a.1) 2 P := Lp.memLp (klCoordLp hX lam f a.1)
  have hmem_b : MemLp (klCoord hX lam f b.1) 2 P := Lp.memLp (klCoordLp hX lam f b.1)
  change cov[klCoord hX lam f a.1, klCoord hX lam f b.1; P] = 0
  rw [covariance_eq_sub hmem_a hmem_b, integral_klCoord_eq_zero hX hcont hmean lam f a.1,
    integral_klCoord_eq_zero hX hcont hmean lam f b.1, mul_zero, sub_zero]
  have hinner := horth_kl.inner_eq_zero (Subtype.coe_ne_coe.mpr hab).symm
  rw [L2.inner_def] at hinner
  simpa only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, coeFn_klCoordLp] using hinner

private lemma fredholm_to_mercer_heig {ι : Type*}
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ}
    {lam : ι → ℝ} {f' : ι → ℝ → ℝ}
    (hK_symm : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K (t, s))
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K' s t) (hlam : ∀ j : ι, 0 < lam j)
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s) (j : ι) (t : Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, K' t s * f' j s = (lam j)⁻¹ * f' j t := by
  have hcongr : ∫ s in (0 : ℝ)..1, K' t s * f' j s = ∫ s in (0 : ℝ)..1, K' s t * f' j s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [← hK t ⟨s, hs⟩, hK_symm t ⟨s, hs⟩, hK ⟨s, hs⟩ t]
  rw [hcongr]; have h := heig j t; have hne := (hlam j).ne'; field_simp [hne] at h ⊢; linarith

/-- **Pure kernel-level Fredholm–Mercer diagonal series on `Set.Icc (0 : ℝ) 1`**: for any symmetric
positive semidefinite `K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)` and complete orthonormal
eigenfamily satisfying `f'(t) = λ_j ∫₀¹ K'(s, t) f'(s) ds` with `λ_j > 0`,
`HasSum (fun j ↦ (f' j t) ^ 2 / lam j) (K' t t)` holds for all `t ∈ [0, 1]`. -/
theorem hasSum_fredholm_mercer_diag_Icc {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} (hK_symm : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K (t, s))
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun a b ↦ K (x a, x b)).PosSemidef)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K' s t)
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j) (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ι ↦ (f' j t) ^ 2 / lam j) (K' t t) :=
  (hasSum_mercer_pointwise_Icc zero_lt_one hK_psd hK hf horth
    (fredholm_to_mercer_heig hK_symm hK hlam heig) hspan t t).congr_fun fun _ ↦ by ring

/-- **Uniform convergence of the Fredholm–Mercer diagonal series on `Set.Icc (0 : ℝ) 1`**. -/
theorem tendstoUniformly_fredholm_mercer_diag_Icc
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_symm : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K (t, s))
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun a b ↦ K (x a, x b)).PosSemidef)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K' s t)
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j) (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦ ∑ j ∈ F, (f' j t) ^ 2 / lam j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ K' t t) atTop := by
  have hunif := tendstoUniformly_mercer_Icc zero_lt_one hK_psd hK hf horth
    (fredholm_to_mercer_heig hK_symm hK hlam heig) hspan
  rw [Metric.tendstoUniformly_iff] at hunif ⊢; intro ε hε
  filter_upwards [hunif ε hε] with F hF t
  have hdiag := hF (t, t); rw [hK t t] at hdiag
  refine (le_of_eq ?_).trans_lt hdiag; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Karhunen–Loève variance expansion**: under Fredholm eigenfunction hypotheses and spectral
completeness on `(ker T_K)⊥`, `k(t, t) = ∑_j f_j(t)² / λ_j` holds pointwise on `[0, 1]`. -/
theorem hasSum_karhunenLoeve_var (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ι ↦ (f' j t) ^ 2 / lam j) (K' t t) :=
  hasSum_fredholm_mercer_diag_Icc (processCovKernel_symm hX hcont)
    (posSemidef_processCovKernel hX hcont) hK hlam hf horth heig hspan t

/-- **Uniform convergence of the Karhunen–Loève variance series** on `Set.Icc (0 : ℝ) 1`. -/
theorem tendstoUniformly_karhunenLoeve_var (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦ ∑ j ∈ F, (f' j t) ^ 2 / lam j)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ K' t t) atTop :=
  tendstoUniformly_fredholm_mercer_diag_Icc (processCovKernel_symm hX hcont)
    (posSemidef_processCovKernel hX hcont) hK hlam hf horth heig hspan

/-- **Exact `L²(P)` Karhunen–Loève truncation identity**: for any finite index set `F : Finset ι`,
the squared `L²(P)` norm of `processL2 hX t - ∑ j ∈ F, (λ_j^{-1/2} f_j(t)) • klCoordLp j` equals
`K'(t, t) - ∑ j ∈ F, f_j(t)² / λ_j`. -/
theorem norm_processL2_sub_klPartialSum_sq (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) :
    ‖processL2 hX t -
        ∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) • klCoordLp hX lam f j‖ ^ 2 =
      K' t t - ∑ j ∈ F, (f' j t) ^ 2 / lam j := by
  have horth_kl := orthonormal_klCoordLp hX hcont hlam hK hf horth heig
  let c : ι → ℝ := fun j ↦ (lam j) ^ (-(1 / 2 : ℝ)) * f' j t
  have hsq_c (j : ι) : (c j) ^ 2 = (f' j t) ^ 2 / lam j := by
    dsimp only [c]; rw [Real.rpow_neg (hlam j).le, ← Real.sqrt_eq_rpow, mul_pow, inv_pow,
      Real.sq_sqrt (hlam j).le, inv_mul_eq_div]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  have hxx : ⟪processL2 hX t, processL2 hX t⟫_ℝ = K' t t := by
    rw [← processCovKernel_apply hX hcont (t, t), hK t t]
  have hxs : ⟪processL2 hX t, ∑ j ∈ F, c j • klCoordLp hX lam f j⟫_ℝ =
      ∑ j ∈ F, (f' j t) ^ 2 / lam j := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_processL2_klCoordLp hX hcont hlam hK hf heig j t, ← sq (c j),
      hsq_c j]
  have hsx : ⟪∑ j ∈ F, c j • klCoordLp hX lam f j, processL2 hX t⟫_ℝ =
      ∑ j ∈ F, (f' j t) ^ 2 / lam j := by rw [real_inner_comm, hxs]
  have hss : ⟪∑ j ∈ F, c j • klCoordLp hX lam f j,
      ∑ j ∈ F, c j • klCoordLp hX lam f j⟫_ℝ = ∑ j ∈ F, (f' j t) ^ 2 / lam j := by
    rw [horth_kl.inner_sum c c F]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.conj_to_real, ← sq, hsq_c j]
  rw [hxx, hxs, hsx, hss]; ring

/-- **Karhunen–Loève `L²(P)` expansion**: for every `t ∈ [0, 1]`, the series
`∑_j (λ_j^{-1/2} f_j(t)) • Z_j` converges unconditionally in `Lp ℝ 2 P` to `processL2 hX t`. -/
theorem hasSum_karhunenLoeve (hX : IsGaussianProcess X P) (hcont : Continuous (processL2 hX))
    {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ}
    (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0)
    (t : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ι ↦ ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) • klCoordLp hX lam f j)
      (processL2 hX t) := by
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  have hvar := hasSum_karhunenLoeve_var hX hcont hlam hK hf horth heig hspan t
  rw [HasSum, SummationFilter.unconditional_filter] at hvar
  have hsq_tendsto : Tendsto
      (fun F : Finset ι ↦
        ‖(∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) • klCoordLp hX lam f j) -
          processL2 hX t‖ ^ 2) atTop (𝓝 0) := by
    have heq (F : Finset ι) :
        ‖(∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) • klCoordLp hX lam f j) -
            processL2 hX t‖ ^ 2 = K' t t - ∑ j ∈ F, (f' j t) ^ 2 / lam j := by
      rw [norm_sub_rev, norm_processL2_sub_klPartialSum_sq hX hcont hlam hK hf horth heig F t]
    simp_rw [heq]; simpa [sub_self] using (tendsto_const_nhds (x := K' t t)).sub hvar
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tendsto.sqrt

/-- **Uniform quadratic-mean convergence of the Karhunen–Loève expansion on `[0, 1]`**:
`‖processL2 hX t - ∑ j ∈ F, (λ_j^{-1/2} f_j(t)) • Z_j‖ → 0` uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformly_karhunenLoeve (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX)) {lam : ι → ℝ} {f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {K' : ℝ → ℝ → ℝ} {f' : ι → ℝ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ι ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ι,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly
      (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦
        ‖processL2 hX t -
          ∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) • klCoordLp hX lam f j‖)
      0 atTop := by
  have hunif_var := tendstoUniformly_karhunenLoeve_var hX hcont hlam hK hf horth heig hspan
  rw [Metric.tendstoUniformly_iff] at hunif_var ⊢; intro ε hε
  filter_upwards [hunif_var (ε ^ 2) (sq_pos_of_pos hε)] with F hF t
  have hnorm_sq := norm_processL2_sub_klPartialSum_sq hX hcont hlam hK hf horth heig F t
  have hnonneg : 0 ≤ K' t t - ∑ j ∈ F, (f' j t) ^ 2 / lam j := hnorm_sq ▸ sq_nonneg _
  have hlt : K' t t - ∑ j ∈ F, (f' j t) ^ 2 / lam j < ε ^ 2 := by
    have ht := hF t; rwa [Real.dist_eq, abs_of_nonneg hnonneg] at ht
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq ▸ hlt)

/-- **Itô–Nisio almost-sure uniform convergence of the Karhunen–Loève expansion on `[0, 1]`**
(`Basel13.tex`, lines 137–139): for a centered quadratic-mean continuous Gaussian process `X` with
almost-surely continuous sample paths and a `ℕ+`-indexed orthonormal Fredholm eigenfamily complete
on `(ker T_K)ᗮ`, the partial sums `∑_{k < N} λ_{k+1}^{-1/2} f_{k+1}(t) Z_{k+1}` converge
uniformly on `[0, 1]` to `X(t)` almost surely. -/
theorem ae_tendstoUniformly_karhunenLoeve (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (hpath : ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ X t ω))
    {lam : ℕ+ → ℝ} {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ} {f' : ℕ+ → ℝ → ℝ}
    (hlam : ∀ j : ℕ+, 0 < lam j)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) = K' s t)
    (hf : ∀ (j : ℕ+) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (horth : Orthonormal ℝ
      (fun j : ℕ+ ↦ (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))
    (heig : ∀ (j : ℕ+) (t : Set.Icc (0 : ℝ) 1),
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ℕ+,
        ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : Set.Icc (0 : ℝ) 1) ↦
        ∑ k ∈ Finset.range N,
          ((lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) * f' ⟨k + 1, Nat.succ_pos k⟩ t) *
            klCoord hX lam f ⟨k + 1, Nat.succ_pos k⟩ ω)
      (fun t : Set.Icc (0 : ℝ) 1 ↦ X t ω) atTop := by
  classical
  have := hX.isProbabilityMeasure
  let Xtilde : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    if h : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ X t ω) then ⟨_, h⟩ else 0
  have hXtilde_ae : ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) 1, Xtilde ω t = X t ω := by
    filter_upwards [hpath] with ω hω t
    simp only [Xtilde, dite_eq_left hω, ContinuousMap.coe_mk]
  have hXtilde_gp : IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) 1) (ω : Ω) ↦ Xtilde ω t) P :=
    hX.congr fun t ↦ by filter_upwards [hXtilde_ae] with ω hω; exact (hω t).symm
  let ψ : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun j ↦ ((lam j) ^ (-(1 / 2 : ℝ))) • f j
  have hZ_meas : ∀ j : ℕ+, Measurable (klCoord hX lam f j) := fun j ↦
    (Lp.stronglyMeasurable (klCoordLp hX lam f j)).measurable
  have hZ_indep : iIndepFun (klCoord hX lam f) P :=
    iIndepFun_klCoord hX hcont hmean hlam hK hf horth heig
  have hZ_int : ∀ j : ℕ+, Integrable (klCoord hX lam f j) P := fun j ↦
    (Lp.memLp (klCoordLp hX lam f j)).integrable one_le_two
  have hZ_zero : ∀ j : ℕ+, ∫ ω, klCoord hX lam f j ω ∂P = 0 := fun j ↦
    integral_klCoord_eq_zero hX hcont hmean lam f j
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun j ↦ (j : ℕ) - 1
      left_inv := fun k ↦ by simp
      right_inv := fun j ↦ PNat.eq (by simp; have := j.pos; omega) }
  have h_conv : ∀ t : Set.Icc (0 : ℝ) 1, Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ Xtilde ω t -
        ∑ k ∈ Finset.range N, klCoord hX lam f ⟨k + 1, Nat.succ_pos k⟩ ω *
          ψ ⟨k + 1, Nat.succ_pos k⟩ t) 2 P) atTop (𝓝 0) := by
    intro t
    have hsum_pnat := hasSum_karhunenLoeve hX hcont hlam hK hf horth heig hspan t
    have hsum_nat : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N,
          ((lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) * f' ⟨k + 1, Nat.succ_pos k⟩ t) •
            klCoordLp hX lam f ⟨k + 1, Nat.succ_pos k⟩)
        atTop (𝓝 (processL2 hX t)) :=
      ((e.hasSum_iff.mpr hsum_pnat).tendsto_sum_nat).congr fun _ ↦ rfl
    have hnorm_lim : Tendsto (fun N : ℕ ↦
        ‖processL2 hX t -
          ∑ k ∈ Finset.range N,
            ((lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) * f' ⟨k + 1, Nat.succ_pos k⟩ t) •
              klCoordLp hX lam f ⟨k + 1, Nat.succ_pos k⟩‖)
        atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := processL2 hX t)).sub hsum_nat).norm
    have h_enorm_eq (N : ℕ) :
        eLpNorm (fun ω ↦ Xtilde ω t -
          ∑ k ∈ Finset.range N, klCoord hX lam f ⟨k + 1, Nat.succ_pos k⟩ ω *
            ψ ⟨k + 1, Nat.succ_pos k⟩ t) 2 P =
          ENNReal.ofReal ‖processL2 hX t -
            ∑ k ∈ Finset.range N,
              ((lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
                f' ⟨k + 1, Nat.succ_pos k⟩ t) •
                klCoordLp hX lam f ⟨k + 1, Nat.succ_pos k⟩‖ := by
      let S : Lp ℝ 2 P := ∑ k ∈ Finset.range N,
        ((lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) * f' ⟨k + 1, Nat.succ_pos k⟩ t) •
          klCoordLp hX lam f ⟨k + 1, Nat.succ_pos k⟩
      have hae : (fun ω ↦ Xtilde ω t -
          ∑ k ∈ Finset.range N, klCoord hX lam f ⟨k + 1, Nat.succ_pos k⟩ ω *
            ψ ⟨k + 1, Nat.succ_pos k⟩ t) =ᵐ[P] ⇑(processL2 hX t - S) := by
        filter_upwards [hXtilde_ae, coeFn_processL2 hX t, Lp.coeFn_sub (processL2 hX t) S,
          lp_coeFn_finsetSum_smul (Finset.range N)
            (fun k ↦ (lam ⟨k + 1, Nat.succ_pos k⟩) ^ (-(1 / 2 : ℝ)) *
              f' ⟨k + 1, Nat.succ_pos k⟩ t)
            (fun k ↦ klCoordLp hX lam f ⟨k + 1, Nat.succ_pos k⟩)] with ω hXω hp hsub hsum
        rw [hsub, Pi.sub_apply, hXω t, hp, hsum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let j : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        change klCoord hX lam f j ω * (ψ j) t =
          ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) * ⇑(klCoordLp hX lam f j) ω
        dsimp only [ψ]
        rw [ContinuousMap.smul_apply, smul_eq_mul, hf j t, coeFn_klCoordLp]
        ring
      rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
    simp_rw [h_enorm_eq]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hnorm_lim
  have hiton := ae_tendstoUniformly_pnat_of_indepFun_isGaussianProcess hXtilde_gp
    hZ_meas hZ_indep hZ_int hZ_zero ψ h_conv
  filter_upwards [hiton, hXtilde_ae] with ω hω hXω
  rw [← tendstoUniformlyOn_univ] at hω ⊢
  refine (hω.congr_right fun t _ ↦ hXω t).congr (Eventually.of_forall fun N t _ ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let j : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  change klCoord hX lam f j ω * (ψ j) t =
    ((lam j) ^ (-(1 / 2 : ℝ)) * f' j t) * klCoord hX lam f j ω
  dsimp only [ψ]
  rw [ContinuousMap.smul_apply, smul_eq_mul, hf j t]
  ring

/-- **Existence of a countable Karhunen–Loève expansion**: every centered quadratic-mean continuous
Gaussian process `X` on `[0, 1]` admits a countable family of positive Fredholm eigenvalues
`lam : ι → ℝ` and `L²([0, 1])`-orthonormal continuous eigenfunctions `f : ι → C(Set.Icc 0 1, ℝ)`
which are complete on `(ker T_k)ᗮ`, such that the Karhunen–Loève coordinates `klCoord hX lam f`
are i.i.d. `N(0, 1)`, the series `∑_j (λ_j^{-1/2} f_j(t)) • Z_j` converges in `L²(P)` uniformly
on `[0, 1]` to `processL2 hX t`, and the variance series `∑_j f_j(t)² / λ_j` converges uniformly on
`[0, 1]` to `processCovKernel hX hcont (t, t)`. -/
theorem exists_karhunenLoeve_expansion (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0) :
    ∃ (ι : Type) (_ : Countable ι) (lam : ι → ℝ) (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ j, 0 < lam j) ∧
      Orthonormal ℝ (fun j : ι ↦
        (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) ∧
      (∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
        f j t = lam j * ∫ s : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) * f j s
          ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ∧
      (∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
        (∀ j : ι, ⟪(f j).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) →
        hilbertSchmidtIntegralCLM
          ((processCovKernel hX hcont).toLp 2
            ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
              (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) ∧
      (∀ j, HasLaw (klCoord hX lam f j) (gaussianReal 0 1) P) ∧
      iIndepFun (klCoord hX lam f) P ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        HasSum (fun j ↦ ((lam j) ^ (-(1 / 2 : ℝ)) * f j t) • klCoordLp hX lam f j)
          (processL2 hX t)) ∧
      TendstoUniformly
        (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦
          ‖processL2 hX t -
            ∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f j t) • klCoordLp hX lam f j‖)
        0 atTop ∧
      TendstoUniformly
        (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦ ∑ j ∈ F, (f j t) ^ 2 / lam j)
        (fun t : Set.Icc (0 : ℝ) 1 ↦ processCovKernel hX hcont (t, t)) atTop := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have := isOpenPosMeasure_comap_subtype_Icc zero_lt_one
  obtain ⟨ι, hcount, ν, f, hν_pos, horth, heig_mercer, hspan, -, -, -, -⟩ :=
    exists_countable_mercer_expansion (μ := μ) (posSemidef_processCovKernel hX hcont)
  let lam : ι → ℝ := fun j ↦ (ν j)⁻¹
  have hlam : ∀ j, 0 < lam j := fun j ↦ inv_pos.mpr (hν_pos j)
  have heig_μ (j : ι) (t : Set.Icc (0 : ℝ) 1) :
      f j t = lam j * ∫ s : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) * f j s ∂μ := by
    have hsymm :
        ∫ s : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) * f j s ∂μ =
          ∫ s : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (t, s) * f j s ∂μ :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by
        dsimp only; rw [processCovKernel_symm hX hcont s t])
    rw [hsymm, heig_mercer j t, ← mul_assoc, inv_mul_cancel₀ (hν_pos j).ne', one_mul]
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨min 1 (max 0 r), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hclamp (t : Set.Icc (0 : ℝ) 1) : clamp t.1 = t := by
    ext; simp [clamp, max_eq_right t.2.1, min_eq_right t.2.2]
  let K' : ℝ → ℝ → ℝ := fun s t ↦ processCovKernel hX hcont (clamp s, clamp t)
  let f' : ι → ℝ → ℝ := fun j t ↦ f j (clamp t)
  have hK (s t : Set.Icc (0 : ℝ) 1) : processCovKernel hX hcont (s, t) = K' s t := by
    simp only [K', hclamp]
  have hf (j : ι) (t : Set.Icc (0 : ℝ) 1) : f j t = f' j t := by
    simp only [f', hclamp]
  have heig_int (j : ι) (t : Set.Icc (0 : ℝ) 1) :
      f' j t = lam j * ∫ s in (0 : ℝ)..1, K' s t * f' j s := by
    rw [← hf j t, ← integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g := fun s : Set.Icc (0 : ℝ) 1 ↦ processCovKernel hX hcont (s, t) * f j s)
      (g' := fun s ↦ K' s t * f' j s) (fun s ↦ by rw [hK s t, hf j s])]
    exact heig_μ j t
  refine ⟨ι, hcount, lam, f, hlam, horth, heig_μ, hspan,
    fun j ↦ hasLaw_klCoord hX hcont hmean hlam hK hf horth heig_int j,
    iIndepFun_klCoord hX hcont hmean hlam hK hf horth heig_int,
    fun t ↦ ?_, ?_, ?_⟩
  · simpa only [← hf] using hasSum_karhunenLoeve hX hcont hlam hK hf horth heig_int hspan t
  · simpa only [← hf] using tendstoUniformly_karhunenLoeve hX hcont hlam hK hf horth heig_int hspan
  · simpa only [← hf, ← hK] using
      tendstoUniformly_karhunenLoeve_var hX hcont hlam hK hf horth heig_int hspan

/-- **Orthonormal Hilbert basis of `L²([0, 1])` from a strictly positive-definite covariance
kernel** (`Basel13.tex`, lines 135–137): when the Hilbert–Schmidt covariance operator `T_k` has
trivial kernel (`∀ u, T_k u = 0 → u = 0`), the continuous Karhunen–Loève eigenfunctions `(f j)`
form a Hilbert basis `b : HilbertBasis ι ℝ (Lp ℝ 2 μ)` of `L²([0, 1])` satisfying `∀ j, b j =
(f j).toLp 2 μ ℝ`, alongside all Karhunen–Loève expansion properties. -/
theorem exists_karhunenLoeve_hilbertBasis_of_ker_eq_bot (hX : IsGaussianProcess X P)
    (hcont : Continuous (processL2 hX))
    (hmean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0)
    (hker : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      hilbertSchmidtIntegralCLM
        ((processCovKernel hX hcont).toLp 2
          ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
            (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 →
      u = 0) :
    ∃ (ι : Type) (_ : Countable ι) (lam : ι → ℝ) (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))),
      (∀ j, b j = (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) ∧
      (∀ j, 0 < lam j) ∧
      (∀ (j : ι) (t : Set.Icc (0 : ℝ) 1),
        f j t = lam j * ∫ s : Set.Icc (0 : ℝ) 1, processCovKernel hX hcont (s, t) * f j s
          ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ∧
      (∀ j, HasLaw (klCoord hX lam f j) (gaussianReal 0 1) P) ∧
      iIndepFun (klCoord hX lam f) P ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        HasSum (fun j ↦ ((lam j) ^ (-(1 / 2 : ℝ)) * f j t) • klCoordLp hX lam f j)
          (processL2 hX t)) ∧
      TendstoUniformly
        (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦
          ‖processL2 hX t -
            ∑ j ∈ F, ((lam j) ^ (-(1 / 2 : ℝ)) * f j t) • klCoordLp hX lam f j‖)
        0 atTop ∧
      TendstoUniformly
        (fun (F : Finset ι) (t : Set.Icc (0 : ℝ) 1) ↦ ∑ j ∈ F, (f j t) ^ 2 / lam j)
        (fun t : Set.Icc (0 : ℝ) 1 ↦ processCovKernel hX hcont (t, t)) atTop := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  obtain ⟨ι, hcount, lam, f, hlam, horth, heig, hspan, hlaw, hindep, hhasSum, hunif, hvar⟩ :=
    exists_karhunenLoeve_expansion hX hcont hmean
  have hbot : (Submodule.span ℝ (Set.range fun j : ι ↦ (f j).toLp 2 μ ℝ))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine hker u (hspan u fun j ↦ ?_)
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨j, rfl⟩)
  let b : HilbertBasis ι ℝ (Lp ℝ 2 μ) := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  have hb : ∀ j : ι, b j = (f j).toLp 2 μ ℝ := fun j ↦
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hbot) j
  exact ⟨ι, hcount, lam, f, b, hb, hlam, heig, hlaw, hindep, hhasSum, hunif, hvar⟩

end KarhunenLoeve

end Papers.arxiv_2103_13249
