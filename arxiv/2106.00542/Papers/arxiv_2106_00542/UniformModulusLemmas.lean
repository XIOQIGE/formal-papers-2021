module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.Defs

import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Auxiliary Lemmas for the Uniform Modulus of Continuity

This module proves the three families of lemmas supporting the uniform modulus of continuity for
chi-square processes (`arXiv:2106.00542`):

1. **Lemma 2.1 (`lem-G` / `Gbound`)**: Definition of `scaledCovKernel`
   (`V(u, v) = U(u, v) / U(d, d)`) and `remainderProcess` (`G(u, v)`), the orthogonal projection
   decomposition `(2.50mm)`, the rearrangement `(a02)`, Cauchy–Schwarz bounds on `|1 - V(v, d)|`
   and `|V(u, d) - V(v, d)|`, and the pointwise remainder bound `abs_remainderProcess_le`.
2. **Sharp Conditional Repairs of Lemma 2.2 (`lem-med` / `medgen`)**:
   - `borell_tis_sum_increment_sup_tail`: unconditional Borell–TIS upper tail bound for the sum
     `∑ i, sup_{u ∈ Δ} |η_i u - η_i d|` around `k * 𝔼[M₁]` with strict threshold `<` (guarding
     the degenerate `σ_Δ = 0` regime).
   - `borell_tis_sum_increment_sup_median_tail`: mean-to-median replacement via symmetry and the
     mean–median inequality on `closure Δ`.
   - `lem_med_of_asymptotic_median` and `lem_med_of_median_small`: derivation of the literal
     `(medgen)` tail bound `≤ 2 * k * |Δ|^C` when the median is asymptotically negligible relative
     to `σ_Δ * √(log (1 / |Δ|))`.
3. **Sharp Uniform Normal-Tail Ratio Lemma (`(2.45mm)` / `(2.60nn)`)**:
   `tendsto_sup_sigma_div_phi_zero_of_rev1wqu` shows without any monotonicity assumption on `φ`
   that `lim_{δ → 0⁺} sup_{u, v ∈ [0, 1], |u - v| ≤ δ} σ(u, v) / φ |u - v| = 0` whenever
   `realUniformModulusSup φ [0, 1] η₀ → 1` a.s.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Lemma 2.1 (`lem-G` / `Gbound`) and Orthogonal Projection Algebra -/

/-- Scaled covariance kernel `V(u, v) = covKernel η₀ P u v / covKernel η₀ P d d`. -/
noncomputable def scaledCovKernel {Ω : Type*} [MeasurableSpace Ω]
    (η₀ : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) : ℝ :=
  covKernel η₀ P u v / covKernel η₀ P d d

/-- Unfolding characterization of `scaledCovKernel`. -/
theorem scaledCovKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (η₀ : ℝ → Ω → ℝ) (P : Measure Ω) (d : ℝ) :
    scaledCovKernel η₀ P d = fun u v ↦ covKernel η₀ P u v / covKernel η₀ P d d := by
  rfl

@[simp] theorem scaledCovKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (η₀ : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) :
    scaledCovKernel η₀ P d u v = covKernel η₀ P u v / covKernel η₀ P d d := by
  rfl

/-- Orthogonal-projection remainder process
`G(u, v) = (1 - V(v, d)) * η(u) - (1 - V(u, d)) * η(v)` (`(a)`, `(a01)`). -/
noncomputable def remainderProcess {Ω : Type*} [MeasurableSpace Ω]
    (η₀ η : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) (ω : Ω) : ℝ :=
  (1 - scaledCovKernel η₀ P d v d) * η u ω - (1 - scaledCovKernel η₀ P d u d) * η v ω

/-- Unfolding characterization of `remainderProcess`. -/
theorem remainderProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (η₀ η : ℝ → Ω → ℝ) (P : Measure Ω) (d : ℝ) :
    remainderProcess η₀ η P d = fun u v ω ↦
      (1 - scaledCovKernel η₀ P d v d) * η u ω - (1 - scaledCovKernel η₀ P d u d) * η v ω := by
  rfl

@[simp] theorem remainderProcess_apply {Ω : Type*} [MeasurableSpace Ω]
    (η₀ η : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) (ω : Ω) :
    remainderProcess η₀ η P d u v ω =
      (1 - scaledCovKernel η₀ P d v d) * η u ω - (1 - scaledCovKernel η₀ P d u d) * η v ω := by
  rfl

/-- Orthogonal decomposition identity `(2.50mm)`:
`η(u) - η(v) = (V(v, d) * η(u) - V(u, d) * η(v)) + G(u, v)`. -/
theorem sub_eq_orth_add_remainderProcess {Ω : Type*} [MeasurableSpace Ω]
    (η₀ η : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) (ω : Ω) :
    η u ω - η v ω =
      (scaledCovKernel η₀ P d v d * η u ω - scaledCovKernel η₀ P d u d * η v ω) +
        remainderProcess η₀ η P d u v ω := by
  simp only [remainderProcess_apply]
  ring

/-- Algebraic rearrangement `(a02)`:
`G(u, v) = (1 - V(v, d)) * (η(u) - η(v)) + (V(u, d) - V(v, d)) * η(v)`. -/
theorem remainderProcess_eq_sub_add_sub {Ω : Type*} [MeasurableSpace Ω]
    (η₀ η : ℝ → Ω → ℝ) (P : Measure Ω) (d u v : ℝ) (ω : Ω) :
    remainderProcess η₀ η P d u v ω =
      (1 - scaledCovKernel η₀ P d v d) * (η u ω - η v ω) +
        (scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d) * η v ω := by
  simp only [remainderProcess_apply]
  ring

private lemma abs_integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D Y : Ω → ℝ} (hD : MemLp D 2 P) (hY : MemLp Y 2 P) :
    |∫ ω, D ω * Y ω ∂P| ≤ Real.sqrt (∫ ω, D ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, D ω ^ 2 ∂P
  let B : ℝ := ∫ ω, D ω * Y ω ∂P
  let C : ℝ := ∫ ω, Y ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hpos : 0 ≤ ∫ ω, (t * D ω + Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * D ω + Y ω) ^ 2 =
        t ^ 2 * D ω ^ 2 + 2 * t * (D ω * Y ω) + Y ω ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hpos
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul] at hpos
    · exact hpos
    · exact hD.integrable_sq.const_mul (t ^ 2)
    · exact (hD.integrable_mul hY).const_mul (2 * t)
    · exact (hD.integrable_sq.const_mul (t ^ 2)).add ((hD.integrable_mul hY).const_mul (2 * t))
    · exact hY.integrable_sq
  have hB2 : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · rw [← hA0, zero_mul]
      by_contra hne
      push Not at hne
      have hB_ne : B ≠ 0 := by intro hz; rw [hz] at hne; norm_num at hne
      have hq := hquad ((-C - 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at hq
      have hcancel : 2 * ((-C - 1) / (2 * B)) * B = -C - 1 := by field_simp
      linarith
    · have hq := hquad (-B / A)
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos, mul_comm] at hq
      exact hq
  have hsq_rhs : (Real.sqrt A * Real.sqrt C) ^ 2 = A * C := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hB2.trans hsq_rhs.symm.le)
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C)))

/-- Cauchy–Schwarz bound on `|V(u, d) - V(v, d)|`:
`|V(u, d) - V(v, d)| ≤ σ(u, v) / √(U(d, d))`. -/
theorem abs_scaledCovKernel_sub_scaledCovKernel_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    {d u v : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hU_pos : 0 < covKernel η₀ P d d) :
    |scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d| ≤
      Real.sqrt (gaussianIncrementVar η₀ P u v) / Real.sqrt (covKernel η₀ P d d) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have hu_lp : MemLp (η₀ u) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨u, hu⟩).memLp_two
  have hv_lp : MemLp (η₀ v) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨v, hv⟩).memLp_two
  have hd_lp : MemLp (η₀ d) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨d, hd⟩).memLp_two
  have hcov_ud : covKernel η₀ P u d = ∫ ω, η₀ u ω * η₀ d ω ∂P := by
    rw [covKernel_apply, covariance_eq_sub hu_lp hd_lp, hη₀_mean u hu, hη₀_mean d hd]
    simp [Pi.mul_apply]
  have hcov_vd : covKernel η₀ P v d = ∫ ω, η₀ v ω * η₀ d ω ∂P := by
    rw [covKernel_apply, covariance_eq_sub hv_lp hd_lp, hη₀_mean v hv, hη₀_mean d hd]
    simp [Pi.mul_apply]
  have hsub_int : covKernel η₀ P u d - covKernel η₀ P v d =
      ∫ ω, (η₀ u ω - η₀ v ω) * η₀ d ω ∂P := by
    rw [hcov_ud, hcov_vd]
    have hmul_sub : ∫ ω, η₀ u ω * η₀ d ω ∂P - ∫ ω, η₀ v ω * η₀ d ω ∂P =
        ∫ ω, (η₀ u ω * η₀ d ω - η₀ v ω * η₀ d ω) ∂P :=
      (integral_sub (hu_lp.integrable_mul hd_lp) (hv_lp.integrable_mul hd_lp)).symm
    rw [hmul_sub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  have hcs : |∫ ω, (η₀ u ω - η₀ v ω) * η₀ d ω ∂P| ≤
      Real.sqrt (gaussianIncrementVar η₀ P u v) * Real.sqrt (covKernel η₀ P d d) := by
    simpa only [Pi.sub_apply, ← gaussianIncrementVar_apply,
      ← covKernel_self_eq_integral_sq hd_lp (hη₀_mean d hd)] using
      abs_integral_mul_le_sqrt_integral_sq (hu_lp.sub hv_lp) hd_lp
  have hV_sub : scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d =
      (∫ ω, (η₀ u ω - η₀ v ω) * η₀ d ω ∂P) / covKernel η₀ P d d := by
    rw [scaledCovKernel_apply, scaledCovKernel_apply, ← sub_div, hsub_int]
  rw [hV_sub, abs_div, abs_of_pos hU_pos]
  rw [div_le_div_iff₀ hU_pos (Real.sqrt_pos.mpr hU_pos)]
  calc |∫ ω, (η₀ u ω - η₀ v ω) * η₀ d ω ∂P| * Real.sqrt (covKernel η₀ P d d)
      ≤ (Real.sqrt (gaussianIncrementVar η₀ P u v) * Real.sqrt (covKernel η₀ P d d)) *
          Real.sqrt (covKernel η₀ P d d) :=
        mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt (gaussianIncrementVar η₀ P u v) * covKernel η₀ P d d := by
        rw [mul_assoc, Real.mul_self_sqrt hU_pos.le]

/-- Cauchy–Schwarz bound on `|1 - V(v, d)|`:
`|1 - V(v, d)| ≤ σ(d, v) / √(U(d, d))`. -/
theorem abs_one_sub_scaledCovKernel_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    {d v : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hU_pos : 0 < covKernel η₀ P d d) :
    |1 - scaledCovKernel η₀ P d v d| ≤
      Real.sqrt (gaussianIncrementVar η₀ P d v) / Real.sqrt (covKernel η₀ P d d) := by
  have h1 : scaledCovKernel η₀ P d d d = 1 := by
    rw [scaledCovKernel_apply, div_self hU_pos.ne']
  rw [← h1]
  exact abs_scaledCovKernel_sub_scaledCovKernel_le hη₀_gauss hη₀_mean hd hd hv hU_pos

/-- **Lemma 2.1 (`lem-G` / `Gbound`)**:
`|G(u, v) ω| ≤ (σ(d, v) / √(U(d, d))) * |η u ω - η v ω| + (σ(u, v) / √(U(d, d))) * |η v ω|`. -/
theorem abs_remainderProcess_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ η : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    {d u v : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hU_pos : 0 < covKernel η₀ P d d) (ω : Ω) :
    |remainderProcess η₀ η P d u v ω| ≤
      (Real.sqrt (gaussianIncrementVar η₀ P d v) / Real.sqrt (covKernel η₀ P d d)) *
        |η u ω - η v ω| +
      (Real.sqrt (gaussianIncrementVar η₀ P u v) / Real.sqrt (covKernel η₀ P d d)) *
        |η v ω| := by
  rw [remainderProcess_eq_sub_add_sub]
  calc |((1 - scaledCovKernel η₀ P d v d) * (η u ω - η v ω)) +
          ((scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d) * η v ω)|
      ≤ |(1 - scaledCovKernel η₀ P d v d) * (η u ω - η v ω)| +
          |(scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d) * η v ω| := abs_add_le _ _
    _ = |1 - scaledCovKernel η₀ P d v d| * |η u ω - η v ω| +
          |scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d| * |η v ω| := by
        rw [abs_mul, abs_mul]
    _ ≤ (Real.sqrt (gaussianIncrementVar η₀ P d v) / Real.sqrt (covKernel η₀ P d d)) *
          |η u ω - η v ω| +
        (Real.sqrt (gaussianIncrementVar η₀ P u v) / Real.sqrt (covKernel η₀ P d d)) *
          |η v ω| :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (abs_one_sub_scaledCovKernel_le hη₀_gauss hη₀_mean hd hv hU_pos) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right
          (abs_scaledCovKernel_sub_scaledCovKernel_le hη₀_gauss hη₀_mean hd hu hv hU_pos)
          (abs_nonneg _))

/-! ### 2. Sharp Conditional Repairs of Lemma 2.2 (`lem-med`) -/

private lemma sSup_image_closure_eq_of_continuousOn
    {Δ : Set ℝ} (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    sSup (g '' closure Δ) = sSup (g '' Δ) := by
  have hcl_sub : closure Δ ⊆ Set.Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset_iff.mpr hΔ_sub
  have hcl_comp : IsCompact (closure Δ) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hcl_sub
  have hbdd_cl : BddAbove (g '' closure Δ) := hcl_comp.bddAbove_image (hg.mono hcl_sub)
  have hbdd_Δ : BddAbove (g '' Δ) := hbdd_cl.mono (Set.image_mono subset_closure)
  refine le_antisymm ?_ (csSup_le_csSup hbdd_cl (hΔ_ne.image _) (Set.image_mono subset_closure))
  refine csSup_le ((hΔ_ne.mono subset_closure).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont_x : ContinuousWithinAt g (Set.Icc (0 : ℝ) 1) x := hg x (hcl_sub hx)
  rw [Metric.continuousWithinAt_iff] at hcont_x
  obtain ⟨δ, hδ, hδ_map⟩ := hcont_x ε hε
  obtain ⟨y, hy_Δ, hy_dist⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have hgy : dist (g y) (g x) < ε := hδ_map (hΔ_sub hy_Δ) (by rwa [dist_comm])
  rw [Real.dist_eq] at hgy
  have hy_le : g y ≤ sSup (g '' Δ) := le_csSup hbdd_Δ ⟨y, hy_Δ, rfl⟩
  linarith [(abs_sub_lt_iff.mp hgy).2]

private lemma lipschitzWith_incAbsSup {Δ : Set ℝ} (hΔ_ne : Δ.Nonempty)
    (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd_icc : d ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 2 (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      sSup ((fun u ↦ |f ⟨u.1, u.2⟩ - f ⟨d, hd_icc⟩|) ''
        {u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Δ})) := by
  let ΔI : Set (Set.Icc (0 : ℝ) 1) := {u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Δ}
  have hΔI_ne : ΔI.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hΔ_ne
    exact ⟨⟨u₀, hΔ_sub hu₀⟩, hu₀⟩
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ :=
    fun f ↦ sSup ((fun u : Set.Icc (0 : ℝ) 1 ↦ |f u - f ⟨d, hd_icc⟩|) '' ΔI)
  have hbdd : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      BddAbove ((fun u : Set.Icc (0 : ℝ) 1 ↦ |f u - f ⟨d, hd_icc⟩|) '' ΔI) := by
    intro f
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
      ((f.continuous.sub continuous_const).abs.continuousOn)
    exact ⟨B, by rintro _ ⟨u, -, rfl⟩; exact hB ⟨u, Set.mem_univ u, rfl⟩⟩
  have hdiff_le : ∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ), Φ f - Φ g ≤ 2 * dist f g := by
    intro f g
    rw [sub_le_iff_le_add]
    refine csSup_le (hΔI_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : |f u - f ⟨d, hd_icc⟩| - |g u - g ⟨d, hd_icc⟩| ≤ 2 * dist f g := by
      have htri : |f u - f ⟨d, hd_icc⟩| - |g u - g ⟨d, hd_icc⟩| ≤
          |(f u - f ⟨d, hd_icc⟩) - (g u - g ⟨d, hd_icc⟩)| := abs_sub_abs_le_abs_sub _ _
      have hfu : |f u - g u| ≤ dist f g := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
      have hfd : |f ⟨d, hd_icc⟩ - g ⟨d, hd_icc⟩| ≤ dist f g := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨d, hd_icc⟩
      have heq : (f u - f ⟨d, hd_icc⟩) - (g u - g ⟨d, hd_icc⟩) =
          (f u - g u) - (f ⟨d, hd_icc⟩ - g ⟨d, hd_icc⟩) := by ring
      have h2 := abs_sub_le (f u - g u) 0 (f ⟨d, hd_icc⟩ - g ⟨d, hd_icc⟩)
      rw [sub_zero, zero_sub, abs_neg] at h2
      rw [heq] at htri
      linarith
    have hgu : |g u - g ⟨d, hd_icc⟩| ≤ Φ g := le_csSup (hbdd g) ⟨u, hu, rfl⟩
    linarith
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [Real.dist_eq, NNReal.coe_ofNat, abs_sub_le_iff]
  exact ⟨hdiff_le f g, by rw [dist_comm]; exact hdiff_le g f⟩

private lemma measurable_pathToCMap {Ω : Type*} [MeasurableSpace Ω] {η : ℝ → Ω → ℝ}
    (hη_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η t))
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1)) :
    Measurable (fun ω ↦ pathToCMap (fun t ↦ η t ω) (hη_cont ω)) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  simpa [pathToCMap_apply] using hη_meas t.1 t.2

private lemma measurable_incAbsSup {Ω : Type*} [MeasurableSpace Ω] {η : ℝ → Ω → ℝ}
    (hη_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η t))
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    {Δ : Set ℝ} (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    {d : ℝ} (hd : d ∈ Δ) :
    Measurable (fun ω ↦ sSup ((fun u ↦ |η u ω - η d ω|) '' Δ)) := by
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hd
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f ↦
    sSup ((fun u : Set.Icc (0 : ℝ) 1 ↦ |f u - f ⟨d, hd_icc⟩|) ''
      {u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Δ})
  have hΦ_meas : Measurable Φ :=
    (lipschitzWith_incAbsSup hΔ_ne hΔ_sub hd_icc).continuous.measurable
  have hcomp : Φ ∘ (fun ω ↦ pathToCMap (fun t ↦ η t ω) (hη_cont ω)) =
      fun ω ↦ sSup ((fun u ↦ |η u ω - η d ω|) '' Δ) := by
    ext ω; dsimp only [Function.comp_def, Φ]; congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, pathToCMap_apply]
    exact ⟨fun ⟨u, _, huΔ, hr⟩ ↦ ⟨u, huΔ, hr⟩, fun ⟨u, huΔ, hr⟩ ↦ ⟨u, hΔ_sub huΔ, huΔ, hr⟩⟩
  rw [← hcomp]
  exact hΦ_meas.comp (measurable_pathToCMap hη_meas hη_cont)

private lemma incAbsSup_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ η₁ : ℝ → Ω → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hη₁_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₁ t))
    (hη₁_cont : ∀ ω, ContinuousOn (fun t ↦ η₁ t ω) (Set.Icc (0 : ℝ) 1))
    (hlaw : P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₁ t.1 ω) =
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω))
    {Δ : Set ℝ} (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    {d : ℝ} (hd : d ∈ Δ) :
    P.map (fun ω ↦ sSup ((fun u ↦ |η₁ u ω - η₁ d ω|) '' Δ)) =
      P.map (fun ω ↦ sSup ((fun u ↦ |η₀ u ω - η₀ d ω|) '' Δ)) := by
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hd
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f ↦
    sSup ((fun u : Set.Icc (0 : ℝ) 1 ↦ |f u - f ⟨d, hd_icc⟩|) ''
      {u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Δ})
  have hΦ_meas : Measurable Φ :=
    (lipschitzWith_incAbsSup hΔ_ne hΔ_sub hd_icc).continuous.measurable
  let X₀ : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ η₀ t ω) (hη₀_cont ω)
  let X₁ : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ η₁ t ω) (hη₁_cont ω)
  have hX₀_meas : Measurable X₀ := measurable_pathToCMap hη₀_meas hη₀_cont
  have hX₁_meas : Measurable X₁ := measurable_pathToCMap hη₁_meas hη₁_cont
  have h_eval_eq : P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ X₁ ω t) =
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ X₀ ω t) := by
    simpa [X₁, X₀, pathToCMap_apply] using hlaw
  have hmap_cmap : P.map X₁ = P.map X₀ :=
    map_continuousMap_eq_of_map_eval_eq
      (fun t ↦ by simpa [X₁, pathToCMap_apply] using hη₁_meas t.1 t.2)
      (fun t ↦ by simpa [X₀, pathToCMap_apply] using hη₀_meas t.1 t.2)
      h_eval_eq
  have hcomp₀ : Φ ∘ X₀ = fun ω ↦ sSup ((fun u ↦ |η₀ u ω - η₀ d ω|) '' Δ) := by
    ext ω
    dsimp only [Function.comp_def, Φ, X₀]
    congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, pathToCMap_apply]
    exact ⟨fun ⟨u, _, huΔ, hr⟩ ↦ ⟨u, huΔ, hr⟩, fun ⟨u, huΔ, hr⟩ ↦ ⟨u, hΔ_sub huΔ, huΔ, hr⟩⟩
  have hcomp₁ : Φ ∘ X₁ = fun ω ↦ sSup ((fun u ↦ |η₁ u ω - η₁ d ω|) '' Δ) := by
    ext ω
    dsimp only [Function.comp_def, Φ, X₁]
    congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, pathToCMap_apply]
    exact ⟨fun ⟨u, _, huΔ, hr⟩ ↦ ⟨u, huΔ, hr⟩, fun ⟨u, huΔ, hr⟩ ↦ ⟨u, hΔ_sub huΔ, huΔ, hr⟩⟩
  rw [← hcomp₁, ← hcomp₀, ← Measure.map_map hΦ_meas hX₁_meas,
    ← Measure.map_map hΦ_meas hX₀_meas, hmap_cmap]

/-- **Sharp Conditional Repair of Lemma 2.2 (`lem-med`, mean-centered strict form)**:
for `k ≥ 1` independent copies `η 0, ..., η (k - 1)` of a centered continuous-path process
`η₀` on `[0, 1]`, any subset `Δ ⊆ [0, 1]` with `d ∈ Δ` and `0 < diam Δ < 1`, and any `C > 0`,
`P.real {ω | k * (𝔼[M₁] + √(2 * C * σ̃²(|Δ|) * log (1 / |Δ|))) < ∑ i, M_i ω} ≤ k * |Δ|^C`,
where `M₁ ω := sup_{u ∈ Δ} |η ⟨0, hk⟩ u ω - η ⟨0, hk⟩ d ω|`. -/
theorem borell_tis_sum_increment_sup_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ)
    (h_diam_pos : 0 < Metric.diam Δ) (h_diam_lt : Metric.diam Δ < 1)
    {C : ℝ} (hC : 0 < C) :
    let i₀ : Fin k := ⟨0, hk⟩
    let M₁ : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |η i₀ u ω - η i₀ d ω|) '' Δ)
    P.real {ω | (k : ℝ) * ((∫ ω', M₁ ω' ∂P) +
      Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ))) <
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ≤
      (k : ℝ) * (Metric.diam Δ) ^ C := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨_, _, hη_meas, hη_cont, hη_law⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  let M₀ : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |η₀ u ω - η₀ d ω|) '' Δ)
  let M : Fin k → Ω → ℝ := fun i ω ↦ sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)
  have hM_law : ∀ i : Fin k, P.map (M i) = P.map M₀ := fun i ↦
    incAbsSup_map_eq hη₀_meas hη₀_cont (hη_meas i) (hη_cont i) (hη_law i)
      ⟨d, hd⟩ hΔ_sub hd
  have hM_meas : ∀ i : Fin k, Measurable (M i) := fun i ↦
    measurable_incAbsSup (hη_meas i) (hη_cont i) ⟨d, hd⟩ hΔ_sub hd
  have hM₀_meas : Measurable M₀ := measurable_incAbsSup hη₀_meas hη₀_cont ⟨d, hd⟩ hΔ_sub hd
  have hmean_eq : ∫ ω, M i₀ ω ∂P = ∫ ω, M₀ ω ∂P := by
    calc ∫ ω, M i₀ ω ∂P = ∫ y : ℝ, y ∂(P.map (M i₀)) :=
          (integral_map (hM_meas i₀).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ∂(P.map M₀) := by rw [hM_law i₀]
      _ = ∫ ω, M₀ ω ∂P :=
          integral_map hM₀_meas.aemeasurable measurable_id.aestronglyMeasurable
  let σ : ℝ := Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ))
  have hlog_pos : 0 < Real.log (1 / Metric.diam Δ) :=
    Real.log_pos ((one_lt_div h_diam_pos).mpr h_diam_lt)
  let u : ℝ := Real.sqrt (2 * C * Real.log (1 / Metric.diam Δ))
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hσu_eq : σ * u = Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
      Real.log (1 / Metric.diam Δ)) := by
    dsimp only [σ, u]
    rw [← Real.sqrt_mul (supGaussianIncrementVar_nonneg η₀ P Metric.diam_nonneg)]
    congr 1; ring
  have hexp_eq : Real.exp (-u ^ 2 / 2) = (Metric.diam Δ) ^ C := by
    have hu_sq : u ^ 2 = 2 * C * Real.log (1 / Metric.diam Δ) :=
      Real.sq_sqrt (by positivity)
    rw [hu_sq, Real.rpow_def_of_pos h_diam_pos C]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  have hbt := hη₀_gauss.borell_tis_mean_sup_abs_subset_Icc hη₀_mean hη₀_cont hΔ_sub hd
  have htail₀ : P.real {ω | (∫ ω', M₀ ω' ∂P) + σ * u < M₀ ω} ≤ (Metric.diam Δ) ^ C := by
    simpa [M₀, σ, hexp_eq] using hbt.2.1 hu_nonneg
  let thr : ℝ := (∫ ω', M₀ ω' ∂P) + σ * u
  have htail_i : ∀ i : Fin k, P.real {ω | thr < M i ω} ≤ (Metric.diam Δ) ^ C := by
    intro i
    have heq_set : P.real {ω | thr < M i ω} = P.real {ω | thr < M₀ ω} := by
      have h1 : {ω | thr < M i ω} = M i ⁻¹' Set.Ioi thr := rfl
      have h2 : {ω | thr < M₀ ω} = M₀ ⁻¹' Set.Ioi thr := rfl
      simp only [Measure.real, h1, h2]
      rw [← Measure.map_apply (hM_meas i) measurableSet_Ioi, hM_law i,
        Measure.map_apply hM₀_meas measurableSet_Ioi]
    rw [heq_set]
    exact htail₀
  have hsub_union :
      {ω | (k : ℝ) * ((∫ ω', M i₀ ω' ∂P) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) < ∑ i : Fin k, M i ω} ⊆
        ⋃ i : Fin k, {ω | thr < M i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [hmean_eq, ← hσu_eq] at hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    have hle_sum : ∑ i : Fin k, M i ω ≤ (k : ℝ) * thr := by
      calc ∑ i : Fin k, M i ω ≤ ∑ _i : Fin k, thr := Finset.sum_le_sum fun i _ ↦ hnot i
        _ = (k : ℝ) * thr := by simp
    linarith
  have hreal_union :
      P.real (⋃ i : Fin k, {ω | thr < M i ω}) ≤ ∑ i : Fin k, P.real {ω | thr < M i ω} := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top P _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
      ((measure_iUnion_le _).trans_eq (tsum_fintype _))
  calc P.real {ω | (k : ℝ) * ((∫ ω', M i₀ ω' ∂P) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) < ∑ i : Fin k, M i ω}
      ≤ P.real (⋃ i : Fin k, {ω | thr < M i ω}) :=
        measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ ∑ i : Fin k, P.real {ω | thr < M i ω} := hreal_union
    _ ≤ ∑ _i : Fin k, (Metric.diam Δ) ^ C := Finset.sum_le_sum fun i _ ↦ htail_i i
    _ = (k : ℝ) * (Metric.diam Δ) ^ C := by simp

/-- **Sharp Conditional Repair of Lemma 2.2 (`lem-med`, median-centered form)**:
replaces `𝔼[M₁]` in `borell_tis_sum_increment_sup_tail` by `2 * m₁ + 2 * σ_Δ * √(2 log 2)`,
where `m₁` is a median of `sup_{u ∈ Δ} (η₀ u - η₀ d)`. -/
theorem borell_tis_sum_increment_sup_median_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ)
    (h_diam_pos : 0 < Metric.diam Δ) (h_diam_lt : Metric.diam Δ < 1)
    {C m₁ : ℝ} (hC : 0 < C)
    (hm₁ : IsMedian P (fun ω ↦ sSup ((fun u ↦ η₀ u ω - η₀ d ω) '' Δ)) m₁) :
    let σ_Δ : ℝ := Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ))
    P.real {ω | (k : ℝ) * (2 * m₁ + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) +
      Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ))) <
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ≤
      (k : ℝ) * (Metric.diam Δ) ^ C := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨_, _, hη_meas, hη_cont, hη_law⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  let M₀ : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |η₀ u ω - η₀ d ω|) '' Δ)
  let M₁ : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |η i₀ u ω - η i₀ d ω|) '' Δ)
  have hM_law := incAbsSup_map_eq hη₀_meas hη₀_cont (hη_meas i₀) (hη_cont i₀) (hη_law i₀)
    ⟨d, hd⟩ hΔ_sub hd
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hd
  have hM₀_meas : Measurable M₀ := measurable_incAbsSup hη₀_meas hη₀_cont ⟨d, hd⟩ hΔ_sub hd
  have hM₁_meas : Measurable M₁ :=
    measurable_incAbsSup (hη_meas i₀) (hη_cont i₀) ⟨d, hd⟩ hΔ_sub hd
  have hmean_eq : ∫ ω, M₁ ω ∂P = ∫ ω, M₀ ω ∂P := by
    calc ∫ ω, M₁ ω ∂P = ∫ y : ℝ, y ∂(P.map M₁) :=
          (integral_map hM₁_meas.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ∂(P.map M₀) := by rw [hM_law]
      _ = ∫ ω, M₀ ω ∂P :=
          integral_map hM₀_meas.aemeasurable measurable_id.aestronglyMeasurable
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let K : Set ℝ := closure Δ
  have hK_sub : K ⊆ I := isClosed_Icc.closure_subset_iff.mpr hΔ_sub
  let S : Set I := {t : I | t.1 ∈ K}
  let X : I → Ω → ℝ := fun t ω ↦ η₀ t.1 ω - η₀ d ω
  have hX_gauss : IsGaussianProcess X P := by
    refine hη₀_gauss.of_isGaussianProcess fun t ↦ ⟨{t, ⟨d, hd_icc⟩},
      { toFun := fun x ↦ x ⟨t, by simp⟩ - x ⟨⟨d, hd_icc⟩, by simp⟩
        map_add' := fun x y ↦ by simp; abel
        map_smul' := fun c x ↦ by simp; ring },
      fun _ ↦ rfl⟩
  have hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0 := fun t _ ↦ by
    dsimp [X]
    rw [integral_sub (hη₀_gauss.hasGaussianLaw_eval t).integrable
      (hη₀_gauss.hasGaussianLaw_eval ⟨d, hd_icc⟩).integrable,
      hη₀_mean t.1 t.2, hη₀_mean d hd_icc, sub_zero]
  have hX_cont : ∀ ω, ContinuousOn (fun t : I ↦ X t ω) S := fun ω ↦
    ((hη₀_cont ω).domRestrict.sub continuous_const).continuousOn
  have hS_ne : S.Nonempty := ⟨⟨d, hd_icc⟩, subset_closure hd⟩
  have hS_comp : IsCompact S :=
    (isClosed_closure.preimage continuous_subtype_val).isCompact
  have h0 : ∀ ω, (0 : ℝ) ∈ (fun t : I ↦ X t ω) '' S := fun ω ↦
    ⟨⟨d, hd_icc⟩, subset_closure hd, by simp [X]⟩
  let σ_Δ : ℝ := Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ))
  have hσ_nonneg : 0 ≤ σ_Δ := Real.sqrt_nonneg _
  have hbdd := hη₀_gauss.supGaussianIncrementVar_bddAbove_of_continuousOn hη₀_mean hη₀_cont
  have hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ_Δ ^ 2 := by
    intro t ht
    have hvar : Var[X t; P] = gaussianIncrementVar η₀ P t.1 d :=
      hη₀_gauss.variance_sub_eq_gaussianIncrementVar (u := t) (v := ⟨d, hd_icc⟩)
        (hη₀_mean t.1 t.2) (hη₀_mean d hd_icc)
    have hdist : |t.1 - d| ≤ Metric.diam Δ := by
      rw [← Real.dist_eq, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem ((Metric.isBounded_Icc 0 1).subset hK_sub) ht
        (subset_closure hd)
    have hle_sup := gaussianIncrementVar_le_supGaussianIncrementVar η₀ P t.2 hd_icc hdist hbdd
    rw [hvar, Real.sq_sqrt (supGaussianIncrementVar_nonneg η₀ P Metric.diam_nonneg)]
    exact hle_sup
  have hsym := hX_gauss.integral_sSup_abs_le_two_mul_integral_sSup
    hX_mean hX_cont hS_ne hS_comp h0
  have hsSup_abs_eq : ∀ ω, sSup ((fun t : I ↦ |X t ω|) '' S) = M₀ ω := by
    intro ω
    have heq_set : (fun t : I ↦ |X t ω|) '' S = (fun u ↦ |η₀ u ω - η₀ d ω|) '' K := by
      ext r; simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, X, S]
      exact ⟨fun ⟨u, _, huK, hr⟩ ↦ ⟨u, huK, hr⟩, fun ⟨u, huK, hr⟩ ↦ ⟨u, hK_sub huK, huK, hr⟩⟩
    rw [heq_set]
    exact sSup_image_closure_eq_of_continuousOn ⟨d, hd⟩ hΔ_sub
      (((hη₀_cont ω).sub continuousOn_const).abs)
  have hsSup_eq : ∀ ω,
      sSup ((fun t : I ↦ X t ω) '' S) = sSup ((fun u ↦ η₀ u ω - η₀ d ω) '' Δ) := by
    intro ω
    have heq_set : (fun t : I ↦ X t ω) '' S = (fun u ↦ η₀ u ω - η₀ d ω) '' K := by
      ext r; simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, X, S]
      exact ⟨fun ⟨u, _, huK, hr⟩ ↦ ⟨u, huK, hr⟩, fun ⟨u, huK, hr⟩ ↦ ⟨u, hK_sub huK, huK, hr⟩⟩
    rw [heq_set]
    exact sSup_image_closure_eq_of_continuousOn ⟨d, hd⟩ hΔ_sub
      ((hη₀_cont ω).sub continuousOn_const)
  have hm_S : IsMedian P (fun ω ↦ sSup ((fun t : I ↦ X t ω) '' S)) m₁ := by
    simpa [hsSup_eq] using hm₁
  have hmed_bnd := hX_gauss.integral_sSup_le_median_add
    hX_mean hX_cont hS_ne hS_comp hσ_nonneg hσ_bound hm_S
  simp_rw [hsSup_abs_eq, hsSup_eq] at hsym hmed_bnd
  have hM₁_le : ∫ ω, M₁ ω ∂P ≤ 2 * m₁ + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) := by
    rw [hmean_eq]
    linarith
  have hsub_ev :
      {ω | (k : ℝ) * (2 * m₁ + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) <
          ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ⊆
      {ω | (k : ℝ) * ((∫ ω', M₁ ω' ∂P) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) <
          ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (∫ ω', M₁ ω' ∂P) +
      Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) ≤
      2 * m₁ + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) hk_nonneg
    linarith
  exact (measureReal_mono hsub_ev (measure_ne_top P _)).trans
    (borell_tis_sum_increment_sup_tail hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont h_copies
      hΔ_sub hd h_diam_pos h_diam_lt hC)

/-- **Conditional Recovery of `(medgen)` (Lemma 2.2) under Explicit `(2.65)` Smallness**:
when the median term `2 * m₁ + 2 * σ_Δ * √(2 log 2)` is strictly absorbed into the gap
`σ_Δ * (√(1 + 2C) - √(2C)) * √(log (1 / |Δ|))`, the literal inequality `(medgen)` holds. -/
theorem lem_med_of_asymptotic_median
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ)
    (h_diam_pos : 0 < Metric.diam Δ) (h_diam_lt : Metric.diam Δ < 1)
    {C m₁ : ℝ} (hC : 0 < C)
    (hm₁ : IsMedian P (fun ω ↦ sSup ((fun u ↦ η₀ u ω - η₀ d ω) '' Δ)) m₁)
    (h_small : 2 * m₁ +
      2 * Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ)) * Real.sqrt (2 * Real.log 2) +
      Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) <
      Real.sqrt ((1 + 2 * C) * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ))) :
    P.real {ω | (k : ℝ) * Real.sqrt ((1 + 2 * C) *
        supGaussianIncrementVar η₀ P (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) ≤
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ≤
      2 * (k : ℝ) * (Metric.diam Δ) ^ C := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsub_ev :
      {ω | (k : ℝ) * Real.sqrt ((1 + 2 * C) * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) ≤
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ⊆
      {ω | (k : ℝ) * (2 * m₁ +
        2 * Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ)) *
          Real.sqrt (2 * Real.log 2) +
        Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
          Real.log (1 / Metric.diam Δ))) <
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (mul_lt_mul_of_pos_left h_small hk_pos).trans_le hω
  have hmed := borell_tis_sum_increment_sup_median_tail hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont
    h_copies hΔ_sub hd h_diam_pos h_diam_lt hC hm₁
  have hrhs : (k : ℝ) * (Metric.diam Δ) ^ C ≤ 2 * (k : ℝ) * (Metric.diam Δ) ^ C := by
    have hnn : 0 ≤ (k : ℝ) * (Metric.diam Δ) ^ C :=
      mul_nonneg hk_pos.le (Real.rpow_nonneg Metric.diam_nonneg C)
    linarith
  exact ((measureReal_mono hsub_ev (measure_ne_top P _)).trans hmed).trans hrhs

/-- Variant of `lem_med_of_asymptotic_median` deduced from an explicit ratio bound
`m₁ ≤ c * σ_Δ * √(log (1 / |Δ|))` whenever `σ_Δ > 0` and `|Δ|` is small enough that
`2 * c + 2 * √(2 log 2) / √(log (1 / |Δ|)) < √(1 + 2C) - √(2C)`. -/
theorem lem_med_of_median_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ)
    (h_diam_pos : 0 < Metric.diam Δ) (h_diam_lt : Metric.diam Δ < 1)
    {C m₁ c : ℝ} (hC : 0 < C)
    (hσ_pos : 0 < Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ)))
    (hm₁ : IsMedian P (fun ω ↦ sSup ((fun u ↦ η₀ u ω - η₀ d ω) '' Δ)) m₁)
    (hm₁_bound : m₁ ≤ c * Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ)) *
      Real.sqrt (Real.log (1 / Metric.diam Δ)))
    (hc_small : 2 * c +
      2 * Real.sqrt (2 * Real.log 2) / Real.sqrt (Real.log (1 / Metric.diam Δ)) <
      Real.sqrt (1 + 2 * C) - Real.sqrt (2 * C)) :
    P.real {ω | (k : ℝ) * Real.sqrt ((1 + 2 * C) *
        supGaussianIncrementVar η₀ P (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) ≤
        ∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' Δ)} ≤
      2 * (k : ℝ) * (Metric.diam Δ) ^ C := by
  let σ_Δ : ℝ := Real.sqrt (supGaussianIncrementVar η₀ P (Metric.diam Δ))
  let L : ℝ := Real.sqrt (Real.log (1 / Metric.diam Δ))
  have hlog_pos : 0 < Real.log (1 / Metric.diam Δ) :=
    Real.log_pos ((one_lt_div h_diam_pos).mpr h_diam_lt)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hlog_pos
  have hσL_pos : 0 < σ_Δ * L := mul_pos hσ_pos hL_pos
  have h1 : Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
      Real.log (1 / Metric.diam Δ)) = Real.sqrt (2 * C) * (σ_Δ * L) := by
    rw [show 2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) * Real.log (1 / Metric.diam Δ) =
        (2 * C) * (supGaussianIncrementVar η₀ P (Metric.diam Δ) * Real.log (1 / Metric.diam Δ)) by
      ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (supGaussianIncrementVar_nonneg η₀ P Metric.diam_nonneg)]
  have h2 : Real.sqrt ((1 + 2 * C) * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
      Real.log (1 / Metric.diam Δ)) = Real.sqrt (1 + 2 * C) * (σ_Δ * L) := by
    rw [show (1 + 2 * C) * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ) =
        (1 + 2 * C) *
          (supGaussianIncrementVar η₀ P (Metric.diam Δ) * Real.log (1 / Metric.diam Δ))
      by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (supGaussianIncrementVar_nonneg η₀ P Metric.diam_nonneg)]
  have hmul : (2 * c + 2 * Real.sqrt (2 * Real.log 2) / L) * (σ_Δ * L) <
      (Real.sqrt (1 + 2 * C) - Real.sqrt (2 * C)) * (σ_Δ * L) :=
    mul_lt_mul_of_pos_right hc_small hσL_pos
  have hdiv_cancel : (2 * c + 2 * Real.sqrt (2 * Real.log 2) / L) * (σ_Δ * L) =
      2 * (c * σ_Δ * L) + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp
  have h_small : 2 * m₁ + 2 * σ_Δ * Real.sqrt (2 * Real.log 2) +
      Real.sqrt (2 * C * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) <
      Real.sqrt ((1 + 2 * C) * supGaussianIncrementVar η₀ P (Metric.diam Δ) *
        Real.log (1 / Metric.diam Δ)) := by
    rw [h1, h2]
    linarith
  exact lem_med_of_asymptotic_median hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont h_copies
    hΔ_sub hd h_diam_pos h_diam_lt hC hm₁ h_small

/-! ### 3. Sharp Uniform Normal-Tail Ratio Lemma (`(2.45mm)` / `(2.60nn)`) -/

/-- **Sharp Uniform Normal-Tail Ratio Lemma (`(2.45mm)` / `(2.60nn)`)**:
for any centered continuous-path Gaussian process `η₀` on `[0, 1]` and any positive function
`φ : ℝ → ℝ` on `[0, 1]` (no monotonicity or continuity assumed) such that the uniform modulus
ratio `realUniformModulusSup φ [0, 1] η₀ h → 1` a.s. as `h → 0⁺`,
`sup_{|u - v| ≤ δ, u, v ∈ [0, 1]} σ(u, v) / φ |u - v| → 0` as `δ → 0⁺`. -/
theorem tendsto_sup_sigma_div_phi_zero_of_rev1wqu
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ᵐ ω ∂P,
      Tendsto (realUniformModulusSup φ (Set.Icc 0 1) (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) :
    ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ δ → Real.sqrt (gaussianIncrementVar η₀ P u v) / φ |u - v| ≤ ε := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hforall⟩ := hnot
  have hseq : ∀ n : ℕ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ 1 / ((n : ℝ) + 1) ∧
        ε < Real.sqrt (gaussianIncrementVar η₀ P u v) / φ |u - v| :=
    fun n ↦ hforall (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu v hv hdist hgt using hseq
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (gaussianIncrementVar η₀ P (u n) (v n))
  have hφ_pos : ∀ n : ℕ, 0 < φ |u n - v n| := fun n ↦ by
    refine hφ _ ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [(hu n).1, (hv n).2]
    · linarith [(hu n).2, (hv n).1]
  have hσ_pos : ∀ n : ℕ, 0 < σ n := fun n ↦ by
    have hgt0 : 0 < σ n / φ |u n - v n| := hε.trans (hgt n)
    exact (div_pos_iff_of_pos_right (hφ_pos n)).mp hgt0
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (η₀ (u n) ω - η₀ (v n) ω) / σ n
  have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦
    ((hη₀_meas (u n) (hu n)).sub (hη₀_meas (v n) (hv n))).div_const (σ n)
  have hZ_law : ∀ n : ℕ, HasLaw (Z n) (gaussianReal 0 1) P := by
    intro n
    have hsub := hη₀_gauss.hasGaussianLaw_fun_sub (s := ⟨u n, hu n⟩) (t := ⟨v n, hv n⟩)
    have hmean_sub : ∫ ω, (η₀ (u n) ω - η₀ (v n) ω) ∂P = 0 := by
      rw [integral_sub (hη₀_gauss.hasGaussianLaw_eval ⟨u n, hu n⟩).integrable
        (hη₀_gauss.hasGaussianLaw_eval ⟨v n, hv n⟩).integrable,
        hη₀_mean (u n) (hu n), hη₀_mean (v n) (hv n), sub_zero]
    have hvar_sub : Var[fun ω ↦ η₀ (u n) ω - η₀ (v n) ω; P] = (σ n) ^ 2 := by
      have hvar_eq := hη₀_gauss.variance_sub_eq_gaussianIncrementVar
        (u := ⟨u n, hu n⟩) (v := ⟨v n, hv n⟩) (hη₀_mean (u n) (hu n)) (hη₀_mean (v n) (hv n))
      change Var[(fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1) ⟨u n, hu n⟩ -
        (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1) ⟨v n, hv n⟩; P] = (σ n) ^ 2
      rw [hvar_eq]
      dsimp only [σ]
      rw [gaussianIncrementVar_apply, gaussianIncrementVar_apply,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hmap_sub : P.map (fun ω ↦ η₀ (u n) ω - η₀ (v n) ω) =
        gaussianReal 0 ((σ n) ^ 2).toNNReal := by
      simpa [hmean_sub, hvar_sub] using hsub.map_eq_gaussianReal
    have hZ_eq : Z n = (fun x : ℝ ↦ (σ n)⁻¹ * x) ∘ (fun ω ↦ η₀ (u n) ω - η₀ (v n) ω) := by
      ext ω; simp [Z, div_eq_inv_mul]
    have hsub_meas : Measurable (fun ω ↦ η₀ (u n) ω - η₀ (v n) ω) :=
      (hη₀_meas (u n) (hu n)).sub (hη₀_meas (v n) (hv n))
    refine ⟨(hZ_meas n).aemeasurable, ?_⟩
    rw [hZ_eq, ← Measure.map_map (measurable_const_mul _) hsub_meas, hmap_sub,
      gaussianReal_map_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg (σ n)),
        NNReal.coe_one]
      have hne : σ n ≠ 0 := (hσ_pos n).ne'
      field_simp
  have hae_le : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, Z n ω ≤ 2 / ε := by
    filter_upwards [h_unif] with ω hω
    have hbdd_ev := eventually_bddAbove_of_tendsto_realUniformModulusSup_pos zero_lt_one hω
    have hlt_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        realUniformModulusSup φ (Set.Icc 0 1) (fun t ↦ η₀ t ω) h < 2 :=
      hω.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hbdd_ev.and hlt_ev)
    let h₀ : ℝ := min (δ₁ / 2) 1
    have hh₀_pos : 0 < h₀ := lt_min (half_pos hδ₁) zero_lt_one
    have hh₀_mem : h₀ ∈ Metric.ball (0 : ℝ) δ₁ ∩ Set.Ioi 0 := by
      refine ⟨?_, hh₀_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
      linarith [min_le_left (δ₁ / 2) 1]
    obtain ⟨hbdd_h₀, hlt_h₀⟩ := hδ₁_prop hh₀_mem
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hh₀_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_le : |u n - v n| ≤ h₀ := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (hdist n).trans (h1.trans (by simpa [one_div] using hN.le))
    have hmem_set : (η₀ (u n) ω - η₀ (v n) ω) / φ |u n - v n| ∈
        {r : ℝ | ∃ u' ∈ Set.Icc (0 : ℝ) 1, ∃ v' ∈ Set.Icc (0 : ℝ) 1,
          |u' - v'| ≤ h₀ ∧ r = (η₀ u' ω - η₀ v' ω) / φ |u' - v'|} :=
      ⟨u n, hu n, v n, hv n, hdist_le, rfl⟩
    have hratio_lt : (η₀ (u n) ω - η₀ (v n) ω) / φ |u n - v n| < 2 := by
      have hcs : (η₀ (u n) ω - η₀ (v n) ω) / φ |u n - v n| ≤
          realUniformModulusSup φ (Set.Icc 0 1) (fun t ↦ η₀ t ω) h₀ := by
        rw [realUniformModulusSup_def]
        exact le_csSup hbdd_h₀ hmem_set
      exact hcs.trans_lt hlt_h₀
    have hnum_lt : η₀ (u n) ω - η₀ (v n) ω < 2 * φ |u n - v n| :=
      (div_lt_iff₀ (hφ_pos n)).mp hratio_lt
    have hφ_lt : φ |u n - v n| < σ n / ε := by
      rw [lt_div_iff₀ hε]
      have hmul : ε * φ |u n - v n| < σ n := (lt_div_iff₀ (hφ_pos n)).mp (hgt n)
      linarith
    have hZ_lt : Z n ω < 2 / ε := by
      dsimp only [Z]
      rw [div_lt_iff₀ (hσ_pos n)]
      have h2 : 2 * φ |u n - v n| < 2 * (σ n / ε) := by linarith
      linarith [show 2 * (σ n / ε) = 2 / ε * σ n by ring]
    exact hZ_lt.le
  let E : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, {ω | Z n ω ≤ 2 / ε}
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (hZ_meas n) measurableSet_Iic
  have hE_mono : Monotone E := by
    intro M N hMN ω hω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    intro n hn
    exact hω n (hMN.trans hn)
  have hE_union_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, E N := by
    filter_upwards [hae_le] with ω ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    exact hN
  have hE_union_one : P.real (⋃ N : ℕ, E N) = 1 := by
    have hcompl : P (⋃ N : ℕ, E N)ᶜ = 0 := ae_iff.mp hE_union_ae
    have hmeas_u : MeasurableSet (⋃ N : ℕ, E N) := MeasurableSet.iUnion hE_meas
    have hadd := measure_add_measure_compl (μ := P) hmeas_u
    rw [hcompl, add_zero, measure_univ] at hadd
    simp [Measure.real, hadd]
  have hE_le : ∀ N : ℕ, P.real (E N) ≤ cdf (gaussianReal 0 1) (2 / ε) := by
    intro N
    have hsub : E N ⊆ {ω | Z N ω ≤ 2 / ε} := fun ω hω ↦ by
      simp only [E, Set.mem_iInter, Set.mem_ofPred_eq] at hω
      exact hω N le_rfl
    have hle := measureReal_mono hsub (measure_ne_top P _)
    have hpre : {ω | Z N ω ≤ 2 / ε} = Z N ⁻¹' Set.Iic (2 / ε) := rfl
    rw [hpre] at hle
    simp only [Measure.real] at hle
    rw [← Measure.map_apply (hZ_meas N) measurableSet_Iic, (hZ_law N).map_eq] at hle
    simpa [cdf_eq_real, Measure.real] using hle
  have htend : Tendsto (fun N : ℕ ↦ P.real (E N)) atTop (𝓝 (P.real (⋃ N : ℕ, E N))) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P (⋃ N : ℕ, E N))).comp
        (tendsto_measure_iUnion_atTop (μ := P) hE_mono)
  rw [hE_union_one] at htend
  have h_one_le : (1 : ℝ) ≤ cdf (gaussianReal 0 1) (2 / ε) := le_of_tendsto' htend hE_le
  have h_lt_one := TauCeti.Probability.cdf_gaussianReal_lt_one (0 : ℝ) one_ne_zero (2 / ε)
  linarith

end Papers.arxiv_2106_00542
