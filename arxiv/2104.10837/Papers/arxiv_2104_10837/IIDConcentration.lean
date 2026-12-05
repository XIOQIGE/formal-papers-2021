module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2104_10837.BallConcentration
public import Papers.arxiv_2104_10837.ContinuumOperator
public import Papers.arxiv_2104_10837.Defs
public import Papers.arxiv_2104_10837.SampleSpace

import Papers.arxiv_2104_10837.KernelEstimates

/-!
# Concentration for Unperturbed Geometric Graphs

Finite-sample high-probability concentration for unperturbed degrees, labeled degrees, and
uniform $C^3(\overline{\Omega})$ graph-Laplacian consistency on
$\Omega_N \setminus \partial_{2\varepsilon}\Omega$ (`arXiv:2104.10837v1`, Appendix A).

## Main declarations

* `Papers.arxiv_2104_10837.lemma_app_iidAss`:
  high-probability unperturbed graph concentration (`\label{lem:app:iidAss}`).
* `Papers.arxiv_2104_10837.lemma_app_iidAss_margin`:
  margin variant on `interiorRegion Ω (2 * ε - r)` with $C^3$ test functions on
  `Metric.thickening 1 Ω`.
* `Papers.arxiv_2104_10837.lemma_app_iidAss_core`:
  parametrized domain-extension core used for adversarial perturbations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`), Appendix A:
`\label{lem:app:iidAss}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 4. Concentration of Unperturbed Graph Quantities (`lem:app:iidAss`) -/

section IIDConcentration

/-- Pointwise graph-to-continuum Laplacian error bound for $\varphi \in C^3(\overline{S})$
from degree, first-moment, and second-moment bounds on $B(x_i, 2\varepsilon) \subseteq S$. -/
theorem abs_div_graphLaplacian_sub_continuumLaplacian_le {d N : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω) (hΩS : Ω ⊆ S)
    (hS_bdd : Bornology.IsBounded S) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {C_L : ℝ} (hC_L : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
      ∀ x ∈ Ω, |continuumLaplacian η ρ φ x| ≤ C_L * c3Norm Ω φ)
    {ε β D₀ D₁ D₂ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hβ : ε ^ 2 ≤ β)
    (hN_pos : 0 < N) {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hiΩ : x i ∈ Ω)
    (hball_sub : Metric.ball (x i) (2 * ε) ⊆ S) (hdeg_bd : nodeDegree η ε x i ≤ D₀ * N)
    (h1_bd : ∀ k : Fin d, |∑ j : Fin N, rawWeight η ε x i j * (x j k - x i k)| ≤
      D₁ * N * ε * Real.sqrt β)
    (h2_bd : ∀ k l : Fin d,
      |∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))| ≤
      D₂ * N * ε ^ 2)
    (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hCL0 : 0 ≤ C_L)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsC3OnClosure S φ) :
    |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun m ↦ φ (x m)) i -
        continuumLaplacian η ρ φ (x i)| ≤
      ((d : ℝ) * D₁ + (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ + (4 / 3 : ℝ) * D₀ + C_L) *
        c3Norm S φ * (Real.sqrt β / ε) := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ)
  have hone_le_ratio : 1 ≤ Real.sqrt β / ε := (one_le_div hε_pos).mpr hε_le_sqrtβ
  have hε_le_ratio : ε ≤ Real.sqrt β / ε := hε_le.trans hone_le_ratio
  have hφ_mono := c3Norm_mono hΩS hΩ.nonempty hS_bdd hφ
  have hc3_nn : 0 ≤ c3Norm S φ := c3Norm_nonneg S φ
  let R : Fin N → ℝ := fun j ↦
    φ (x j) - (φ (x i) + fderiv ℝ φ (x i) (x j - x i) +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ (x i) (fun _ ↦ x j - x i))
  have hR_bd : ∀ j : Fin N, dist (x i) (x j) < 2 * ε →
      |R j| ≤ (4 / 3 : ℝ) * c3Norm S φ * ε ^ 3 := fun j hdist ↦ by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x i + t • (x j - x i) ∈ closure S := fun t ht ↦
      subset_closure (hball_sub ((convex_ball (x i) (2 * ε)).add_smul_sub_mem
        (Metric.mem_ball_self (by linarith))
        (by simpa [Metric.mem_ball, dist_comm] using hdist) ht))
    have htay := abs_sub_taylor_two_le_c3Norm hS_bdd hφ hseg
    have hnorm : ‖x j - x i‖ ≤ 2 * ε := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hdist.le
    calc |R j| = |φ (x i + (x j - x i)) - (φ (x i) + fderiv ℝ φ (x i) (x j - x i) +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ (x i) (fun _ ↦ x j - x i))| := by
          simp [R, add_sub_cancel]
      _ ≤ c3Norm S φ * ‖x j - x i‖ ^ 3 / 6 := htay
      _ ≤ c3Norm S φ * (2 * ε) ^ 3 / 6 := by gcongr
      _ = (4 / 3 : ℝ) * c3Norm S φ * ε ^ 3 := by ring
  have hφ_cd2 : ContDiffAt ℝ 2 φ (x i) :=
    (hφ.contDiffAt (subset_closure (hΩS hiΩ))).of_le (by norm_num)
  have hlap_eq : graphLaplacian η ε x (fun m ↦ φ (x m)) i =
      -(∑ k : Fin d, partialDeriv k φ (x i) * ∑ j : Fin N, rawWeight η ε x i j * (x j k - x i k)) -
      (1 / 2 : ℝ) * ∑ k : Fin d, ∑ l : Fin d,
        partialDeriv k (partialDeriv l φ) (x i) *
          ∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l)) -
      ∑ j : Fin N, rawWeight η ε x i j * R j := by
    rw [graphLaplacian_eq_sum_rawWeight]
    have hpt : ∀ j : Fin N, rawWeight η ε x i j * (φ (x i) - φ (x j)) =
        -(∑ k : Fin d, partialDeriv k φ (x i) * (rawWeight η ε x i j * (x j k - x i k))) -
        (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l φ) (x i) *
          (rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l)))) -
        rawWeight η ε x i j * R j := fun j ↦ by
      have hfd := fderiv_apply_eq_sum_partialDeriv φ (x i) (x j - x i)
      have h2d := iteratedFDeriv_two_apply_eq_sum_partialDeriv hφ_cd2 (x j - x i)
      simp only [PiLp.sub_apply] at hfd h2d
      have h1 : rawWeight η ε x i j * fderiv ℝ φ (x i) (x j - x i) =
          ∑ k : Fin d, partialDeriv k φ (x i) * (rawWeight η ε x i j * (x j k - x i k)) := by
        rw [hfd, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : rawWeight η ε x i j *
            ((1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ (x i) (fun _ ↦ x j - x i)) =
          (1 / 2 : ℝ) * ∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l φ) (x i) *
            (rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))) := by
        rw [h2d, mul_left_comm _ (1 / 2 : ℝ)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      calc rawWeight η ε x i j * (φ (x i) - φ (x j))
          = -(rawWeight η ε x i j * fderiv ℝ φ (x i) (x j - x i)) -
              rawWeight η ε x i j *
                ((1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ (x i) (fun _ ↦ x j - x i)) -
              rawWeight η ε x i j * R j := by dsimp [R]; ring
        _ = _ := by rw [h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
    · congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
  have h1_term : |∑ k : Fin d, partialDeriv k φ (x i) *
      ∑ j : Fin N, rawWeight η ε x i j * (x j k - x i k)| ≤
      (d : ℝ) * D₁ * c3Norm S φ * (N : ℝ) * ε * Real.sqrt β := by
    calc |∑ k : Fin d, partialDeriv k φ (x i) *
          ∑ j : Fin N, rawWeight η ε x i j * (x j k - x i k)|
        ≤ ∑ k : Fin d, |partialDeriv k φ (x i)| *
            |∑ j : Fin N, rawWeight η ε x i j * (x j k - x i k)| := by
          simp_rw [← abs_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, c3Norm S φ * (D₁ * N * ε * Real.sqrt β) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul
            (abs_partialDeriv_le_c3Norm hS_bdd hφ k (subset_closure (hΩS hiΩ)))
            (h1_bd k) (abs_nonneg _) hc3_nn
      _ = (d : ℝ) * D₁ * c3Norm S φ * (N : ℝ) * ε * Real.sqrt β := by simp; ring
  have h2_term : |(1 / 2 : ℝ) * ∑ k : Fin d, ∑ l : Fin d,
      partialDeriv k (partialDeriv l φ) (x i) *
        ∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))| ≤
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ * c3Norm S φ * (N : ℝ) * ε ^ 2 := by
    have hsum2 : |∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l φ) (x i) *
          ∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))| ≤
        (d : ℝ) ^ 2 * (c3Norm S φ * (D₂ * N * ε ^ 2)) :=
      calc |∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l φ) (x i) *
            ∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))|
          ≤ ∑ k : Fin d, ∑ l : Fin d, |partialDeriv k (partialDeriv l φ) (x i)| *
              |∑ j : Fin N, rawWeight η ε x i j * ((x j k - x i k) * (x j l - x i l))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              simp_rw [← abs_mul]; exact Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, c3Norm S φ * (D₂ * N * ε ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ mul_le_mul
              (abs_partialDeriv_partialDeriv_le_c3Norm hS_bdd hφ k l (subset_closure (hΩS hiΩ)))
              (h2_bd k l) (abs_nonneg _) hc3_nn
        _ = (d : ℝ) ^ 2 * (c3Norm S φ * (D₂ * N * ε ^ 2)) := by simp; ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hsum2 (by norm_num)).trans_eq (by ring)
  have hR_term : |∑ j : Fin N, rawWeight η ε x i j * R j| ≤
      (4 / 3 : ℝ) * D₀ * c3Norm S φ * (N : ℝ) * ε ^ 3 := by
    calc |∑ j : Fin N, rawWeight η ε x i j * R j|
        ≤ ∑ j : Fin N, rawWeight η ε x i j * |R j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (rawWeight_nonneg hη hε_pos x i j)])
      _ ≤ ∑ j : Fin N, rawWeight η ε x i j * ((4 / 3 : ℝ) * c3Norm S φ * ε ^ 3) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hdist : dist (x i) (x j) < 2 * ε
          · exact mul_le_mul_of_nonneg_left (hR_bd j hdist) (rawWeight_nonneg hη hε_pos x i j)
          · rw [rawWeight_eq_zero_of_ge_two_mul hη hε_pos x (not_lt.mp hdist), zero_mul, zero_mul]
      _ = nodeDegree η ε x i * ((4 / 3 : ℝ) * c3Norm S φ * ε ^ 3) := by
          rw [← Finset.sum_mul, nodeDegree_def]
      _ ≤ (D₀ * N) * ((4 / 3 : ℝ) * c3Norm S φ * ε ^ 3) := by gcongr
      _ = (4 / 3 : ℝ) * D₀ * c3Norm S φ * (N : ℝ) * ε ^ 3 := by ring
  have hgl_bd : |graphLaplacian η ε x (fun m ↦ φ (x m)) i| ≤
      ((d : ℝ) * D₁ * c3Norm S φ * (N : ℝ) * ε * Real.sqrt β) +
      ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ * c3Norm S φ * (N : ℝ) * ε ^ 2) +
      ((4 / 3 : ℝ) * D₀ * c3Norm S φ * (N : ℝ) * ε ^ 3) := by
    rw [hlap_eq]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by
      rw [abs_neg]; exact add_le_add h1_term h2_term)) hR_term)
  have hdiv_gl : |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun m ↦ φ (x m)) i| ≤
      ((d : ℝ) * D₁ + (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ + (4 / 3 : ℝ) * D₀) *
        c3Norm S φ * (Real.sqrt β / ε) := by
    have hden_pos : 0 < (N : ℝ) * ε ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((N : ℝ) * ε ^ 2)), one_div,
      inv_mul_le_iff₀ hden_pos]
    refine hgl_bd.trans ?_
    have h2 : (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ * c3Norm S φ * (N : ℝ) * ε ^ 2 ≤
        (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂ * c3Norm S φ * ((N : ℝ) * ε ^ 2) * (Real.sqrt β / ε) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hone_le_ratio
    have h3 : (4 / 3 : ℝ) * D₀ * c3Norm S φ * (N : ℝ) * ε ^ 3 ≤
        (4 / 3 : ℝ) * D₀ * c3Norm S φ * ((N : ℝ) * ε ^ 2) * (Real.sqrt β / ε) := by
      rw [show (4 / 3 : ℝ) * D₀ * c3Norm S φ * (N : ℝ) * ε ^ 3 =
        ((4 / 3 : ℝ) * D₀ * c3Norm S φ * ((N : ℝ) * ε ^ 2)) * ε by ring]
      exact mul_le_mul_of_nonneg_left hε_le_ratio (by positivity)
    have h1e : (d : ℝ) * D₁ * c3Norm S φ * (N : ℝ) * ε * Real.sqrt β =
        (d : ℝ) * D₁ * c3Norm S φ * ((N : ℝ) * ε ^ 2) * (Real.sqrt β / ε) := by
      field_simp [hε_pos.ne']
    linarith
  have hcont_bd : |continuumLaplacian η ρ φ (x i)| ≤ C_L * c3Norm S φ * (Real.sqrt β / ε) :=
    calc |continuumLaplacian η ρ φ (x i)| ≤ C_L * c3Norm Ω φ := hC_L φ hφ_mono.1 (x i) hiΩ
      _ ≤ C_L * c3Norm S φ := mul_le_mul_of_nonneg_left hφ_mono.2 hCL0
      _ ≤ C_L * c3Norm S φ * (Real.sqrt β / ε) :=
          le_mul_of_one_le_right (by positivity) hone_le_ratio
  calc |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun m ↦ φ (x m)) i -
        continuumLaplacian η ρ φ (x i)|
      ≤ |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun m ↦ φ (x m)) i| +
        |continuumLaplacian η ρ φ (x i)| := abs_sub _ _
    _ ≤ _ := by linarith

lemma lemma_app_iidAss_core {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
      Ω ⊆ S → Bornology.IsBounded S →
      ∀ (N : ℕ) {ε β r : ℝ},
        ε ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Icc (ε ^ 2) 1 →
        0 ≤ r → r ≤ min (ε / 2) (ε * Real.sqrt β) →
        (∀ x ∈ interiorRegion Ω (2 * ε - r), Metric.ball x (2 * ε) ⊆ S) →
        ∃ E_good : Set (SampleSpace d N), MeasurableSet E_good ∧
          (sampleMeasure (densityMeasure Ω ρ) β N).real E_good ≥
            1 - C * N * Real.exp (-c * N * β * ε ^ d) ∧
          ∀ ω ∈ E_good, (∀ i, samplePoints ω i ∈ Ω) →
            ∀ i : Fin N, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
              |nodeDegree η ε (samplePoints ω) i -
                etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β ∧
              c * N ≤ nodeDegree η ε (samplePoints ω) i ∧
              c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i ∧
              ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure S φ →
                |(1 / ((N : ℝ) * ε ^ 2)) *
                    graphLaplacian η ε (samplePoints ω) (fun k ↦ φ (samplePoints ω k)) i -
                  continuumLaplacian η ρ φ (samplePoints ω i)| ≤
                  C * c3Norm S φ * (Real.sqrt β / ε) := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨M_raw, hbd_raw, _⟩ := hρ.exists_upperBound
  let M_ρ : ℝ := max M_raw 1
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one (le_max_right M_raw 1)
  have hρ_bd1 : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M_ρ := fun k hk y hy ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (hbd_raw y hy).1.trans (le_max_left M_raw 1)
    · simpa only [norm_iteratedFDeriv_one] using (hbd_raw y hy).2.1.trans (le_max_left M_raw 1)
  have hρ_bd2 : ∀ k ≤ 2, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M_ρ := fun k hk y hy ↦ by
    rcases Nat.le_succ_iff.mp hk with hk1 | rfl
    · exact hρ_bd1 k hk1 y hy
    · exact (hbd_raw y hy).2.2.trans (le_max_left M_raw 1)
  have hρ_abs : ∀ y ∈ Ω, |ρ y| ≤ M_ρ := fun y hy ↦ (hbd_raw y hy).1.trans (le_max_left M_raw 1)
  have hρ_le : ∀ y ∈ Ω, ρ y ≤ M_ρ := fun y hy ↦ (le_abs_self _).trans (hρ_abs y hy)
  have hη0 : 0 ≤ η 0 := hη.eta_nonneg le_rfl
  obtain ⟨C_m0, hC_m0, hm0_ker⟩ := abs_integral_kernel_mul_rho_sub_le hη.1 hη.2.1 hη.2.2.2.1
    hΩ.isOpen (hρ.contDiffOn.of_le (by norm_num)) hρ_bd1
  obtain ⟨C_m1, hC_m1, hm1_ker⟩ := abs_integral_kernel_mul_coord_mul_rho_sub_le hη.1 hη.2.1
    hη.2.2.2.1 hΩ.isOpen hρ.contDiffOn hρ_bd2
  obtain ⟨V₀, hV₀, hv0⟩ := integral_kernel_sq_mul_rho_le hη.1 hη.2.1 hη.2.2.2.1 hΩ.isOpen
    (fun _ hy ↦ hρ.nonneg hy) hρ_le
  obtain ⟨V₁, hV₁, hv1⟩ := integral_kernel_mul_coord_sq_mul_rho_le hη.1 hη.2.1 hη.2.2.2.1 hΩ.isOpen
    (fun _ hy ↦ hρ.nonneg hy) hρ_le
  obtain ⟨V₂, hV₂, hv2⟩ := integral_kernel_mul_coord_mul_coord_sq_mul_rho_le hη.1 hη.2.1
    hη.2.2.2.1 hΩ.isOpen (fun _ hy ↦ hρ.nonneg hy) hρ_le
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := abs_continuumLaplacian_le η hΩ.isOpen hΩ.isBounded
    (hρ.contDiffOn.of_le (by norm_num)) hρ_bd1
  obtain ⟨τ₀_u, hτ₀_u, C₁_u, hC₁_u, _, _, C_u, hC_u, c_u, hc_u, hball_u⟩ :=
    lemma_app_BallBound_univ_uniform hΩ hρ
  obtain ⟨τ₀_l, hτ₀_l, C₁_l, hC₁_l, _, _, C_l, hC_l, c_l, hc_l, _, hball_l⟩ :=
    lemma_app_BallBound_uniform hΩ hρ
  let vol2 : ℝ := η 0 * M_ρ * 2 ^ d *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hvol2 : 0 ≤ vol2 := by positivity
  let B₀ : ℝ := η 0 * 1 + 1 * vol2 + 1
  let B₁ : ℝ := η 0 * 2 + 2 * vol2 + 1
  let B₂ : ℝ := η 0 * 4 + 4 * vol2 + 1
  let c₀ : ℝ := 1 / (8 * (V₀ + B₀ / 6))
  let c₁ : ℝ := 1 / (8 * (V₁ + B₁ / 6))
  let c₂ : ℝ := 1 / (8 * (V₂ + B₂ / 6))
  let τ₁_u : ℝ := τ₀_u / 2
  let τ₁_l : ℝ := τ₀_l / 2
  let c_deg_u : ℝ := C₁_u * min 1 (τ₁_u ^ d)
  let c_deg_l : ℝ := C₁_l * min 1 (τ₁_l ^ d)
  let c_p_u : ℝ := c_u * min 1 (τ₁_u ^ d)
  let c_p_l : ℝ := c_l * min 1 (τ₁_l ^ d)
  let c : ℝ := min (min (min c₀ c₁) (min c₂ (min c_deg_u c_deg_l))) (min c_p_u c_p_l)
  have hc_pos : 0 < c := by positivity
  let C_b0 := max 2 (Real.exp (c₀ * (2 * B₀)))
  let C_b1 := max 2 (Real.exp (c₁ * (2 * B₁)))
  let C_b2 := max 2 (Real.exp (c₂ * (2 * B₂)))
  let D_deg := 1 + 2 * C_m0
  let D_0 := etaMassConst (d := d) η * M_ρ + D_deg
  let D_1 := 1 + |etaSecondMoment (d := d) η| * M_ρ + 2 * C_m1
  let D_2 := 1 + 4 * vol2
  let D_lap := (d : ℝ) * D_1 + (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D_2 + (4 / 3 : ℝ) * D_0 + C_L
  let C_prob := C_b0 + (d : ℝ) * C_b1 + (d : ℝ) ^ 2 * C_b2 + C_u + C_l
  let C : ℝ := max (c + 1) (max D_deg (max D_lap C_prob))
  have hC_pos : 0 < C := by positivity
  have hc_lt_C : c < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, c, hc_pos, hc_lt_C, fun S hΩS hS_bdd N {ε β r} hε hβ hr0 hr1 hseg ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 1 := hε.2.le
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hβ_le : β ≤ 1 := hβ.2
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, hβ_le⟩
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ_le
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  let I_r : Set (EuclideanSpace ℝ (Fin d)) := interiorRegion Ω (2 * ε - r)
  have hI_meas : MeasurableSet I_r := measurableSet_interiorRegion hΩ.measurableSet (2 * ε - r)
  obtain ⟨E₀, hE₀_meas, hE₀_prob, hE₀_good⟩ := exists_goodSet_kernel_weight (N := N) (W_c := 1)
    hΩ hρ hη hρ_abs hI_meas (w := fun _ _ ↦ 1) measurable_const 0 zero_le_one hV₀
    hε_pos hε_le hβ_pos hβ_le
    (fun _ _ _ ↦ by norm_num)
    (fun x₀ _ ↦ by
      simpa only [mul_one, mul_zero, pow_zero] using
        (hv0 hε_pos x₀).trans_eq (by rw [zpow_neg, zpow_natCast]))
  have hE₁_all : ∀ k : Fin d, ∃ E₁k : Set (SampleSpace d N), MeasurableSet E₁k ∧
      (sampleMeasure μ β N).real E₁k ≥ 1 - C_b1 * N * Real.exp (-c₁ * N * β * ε ^ d) ∧
      ∀ ω ∈ E₁k, ∀ i : Fin N, (ω i).1 ∈ I_r →
        |∑ j : Fin N, (ε ^ d)⁻¹ * η (‖(ω i).1 - (ω j).1‖ / ε) * ((ω j).1 k - (ω i).1 k) -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖(ω i).1 - y‖ / ε) * (y k - (ω i).1 k) * ρ y| ≤
          (N : ℝ) * ε * Real.sqrt β := fun k ↦ by
    have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ y k - x k) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_fst)).measurable
    simpa only [pow_one] using exists_goodSet_kernel_weight (N := N) (W_c := 2) hΩ hρ hη hρ_abs
      hI_meas hm 1 (by norm_num) hV₁ hε_pos hε_le hβ_pos hβ_le
      (fun x₀ y hdist ↦ (PiLp.norm_apply_le (y - x₀) k).trans
        (by rw [norm_sub_rev]; exact hdist.le.trans_eq (by ring)))
      (fun x₀ _ ↦ by
        simpa only [mul_one, pow_one] using (hv1 hε_pos x₀ k).trans_eq (by
          rw [zpow_sub₀ hε_pos.ne', zpow_ofNat, zpow_natCast, div_eq_mul_inv]; ring))
  let E₁_k : Fin d → Set (SampleSpace d N) := fun k ↦ (hE₁_all k).choose
  have hE₁_spec := fun k : Fin d ↦ (hE₁_all k).choose_spec
  obtain ⟨hE₁_meas, hE₁_prob⟩ := exists_goodSet_iInter (fun k ↦ (hE₁_spec k).1)
    (fun k ↦ (hE₁_spec k).2.1)
  have hE₂_all : ∀ p : Fin d × Fin d, ∃ E₂p : Set (SampleSpace d N), MeasurableSet E₂p ∧
      (sampleMeasure μ β N).real E₂p ≥ 1 - C_b2 * N * Real.exp (-c₂ * N * β * ε ^ d) ∧
      ∀ ω ∈ E₂p, ∀ i : Fin N, (ω i).1 ∈ I_r →
        |∑ j : Fin N, (ε ^ d)⁻¹ * η (‖(ω i).1 - (ω j).1‖ / ε) *
            (((ω j).1 p.1 - (ω i).1 p.1) * ((ω j).1 p.2 - (ω i).1 p.2)) -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖(ω i).1 - y‖ / ε) *
            ((y p.1 - (ω i).1 p.1) * (y p.2 - (ω i).1 p.2)) * ρ y| ≤
          (N : ℝ) * ε ^ 2 * Real.sqrt β := fun p ↦ by
    have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        (y p.1 - x p.1) * (y p.2 - x p.2)) :=
      ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.1).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.1).comp continuous_fst)).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).comp continuous_snd).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).comp continuous_fst))).measurable
    exact exists_goodSet_kernel_weight (N := N) (W_c := 4) hΩ hρ hη hρ_abs
      hI_meas hm 2 (by norm_num) hV₂ hε_pos hε_le hβ_pos hβ_le
      (fun x₀ y hdist ↦ by
        have h1 : |y p.1 - x₀ p.1| ≤ 2 * ε :=
          (PiLp.norm_apply_le (y - x₀) p.1).trans (by rw [norm_sub_rev]; exact hdist.le)
        have h2 : |y p.2 - x₀ p.2| ≤ 2 * ε :=
          (PiLp.norm_apply_le (y - x₀) p.2).trans (by rw [norm_sub_rev]; exact hdist.le)
        rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      (fun x₀ _ ↦ by
        have h := (hv2 hε_pos x₀ p.1 p.2).trans_eq
          (by rw [zpow_sub₀ hε_pos.ne', zpow_ofNat, zpow_natCast, div_eq_mul_inv])
        simp only [mul_assoc] at h ⊢
        exact h)
  let E₂_p : (Fin d × Fin d) → Set (SampleSpace d N) := fun p ↦ (hE₂_all p).choose
  have hE₂_spec := fun p : Fin d × Fin d ↦ (hE₂_all p).choose_spec
  obtain ⟨hE₂_meas, hE₂_prob⟩ := exists_goodSet_iInter (fun p ↦ (hE₂_spec p).1)
    (fun p ↦ (hE₂_spec p).2.1)
  let τ_u : ℝ := min ε τ₁_u
  have hτ_u_Ioo : τ_u ∈ Set.Ioo (0 : ℝ) τ₀_u :=
    ⟨lt_min hε_pos (half_pos hτ₀_u), (min_le_right _ _).trans_lt (half_lt_self hτ₀_u)⟩
  obtain ⟨Eu, hEu_meas, hEu_prob, hEu_good⟩ := hball_u N hβ_Icc hτ_u_Ioo
  let τ_l : ℝ := min ε τ₁_l
  have hτ_l_Ioo : τ_l ∈ Set.Ioo (0 : ℝ) τ₀_l :=
    ⟨lt_min hε_pos (half_pos hτ₀_l), (min_le_right _ _).trans_lt (half_lt_self hτ₀_l)⟩
  let El : Set (SampleSpace d N) := {ω | ∀ i : Fin N,
    C₁_l * N * β * τ_l ^ d ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ_l i : ℕ) : ℝ)}
  have hEl_meas : MeasurableSet El := by
    rw [show El = ⋂ i : Fin N, {ω : SampleSpace d N | C₁_l * N * β * τ_l ^ d ≤
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ_l i : ℕ) : ℝ)} from
      by ext ω; simp [El]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_ballSubsetCount_sampleLabels τ_l i)
  have hEl_prob : (sampleMeasure μ β N).real El ≥
      1 - C_l * N * Real.exp (-c_l * N * β * τ_l ^ d) :=
    (hball_l N hβ_Icc hτ_l_Ioo).trans
      (measureReal_mono (fun ω h i ↦ (h i).1) (measure_ne_top _ _))
  obtain ⟨hE01_meas, hE01_prob⟩ := exists_goodSet_inter hE₀_meas hE₁_meas hE₀_prob hE₁_prob
  obtain ⟨hE012_meas, hE012_prob⟩ := exists_goodSet_inter hE01_meas hE₂_meas hE01_prob hE₂_prob
  obtain ⟨hE012u_meas, hE012u_prob⟩ := exists_goodSet_inter hE012_meas hEu_meas hE012_prob hEu_prob
  obtain ⟨hE_all_meas, hE_all_prob⟩ :=
    exists_goodSet_inter hE012u_meas hEl_meas hE012u_prob hEl_prob
  let E_all := (((E₀ ∩ ⋂ k, E₁_k k) ∩ ⋂ p, E₂_p p) ∩ Eu) ∩ El
  have hτ_u_ge : min 1 (τ₁_u ^ d) * ε ^ d ≤ τ_u ^ d := by
    dsimp [τ_u]; rcases le_total ε τ₁_u with h | h
    · rw [min_eq_left h]; exact mul_le_of_le_one_left (pow_nonneg hε_pos.le d) (min_le_left _ _)
    · rw [min_eq_right h]
      exact (mul_le_of_le_one_right (pow_nonneg (half_pos hτ₀_u).le d)
        (pow_le_one₀ hε_pos.le hε_le)).trans'
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hε_pos.le d))
  have hτ_l_ge : min 1 (τ₁_l ^ d) * ε ^ d ≤ τ_l ^ d := by
    dsimp [τ_l]; rcases le_total ε τ₁_l with h | h
    · rw [min_eq_left h]; exact mul_le_of_le_one_left (pow_nonneg hε_pos.le d) (min_le_left _ _)
    · rw [min_eq_right h]
      exact (mul_le_of_le_one_right (pow_nonneg (half_pos hτ₀_l).le d)
        (pow_le_one₀ hε_pos.le hε_le)).trans'
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hε_pos.le d))
  refine ⟨E_all, hE_all_meas, ?_, ?_⟩
  · have hc_le : ∀ {c' : ℝ}, c ≤ c' → (N : ℝ) * Real.exp (-c' * (N : ℝ) * β * ε ^ d) ≤
        (N : ℝ) * Real.exp (-c * (N : ℝ) * β * ε ^ d) := fun {c'} hc' ↦ by
      have hexp : c * (N : ℝ) * β * ε ^ d ≤ c' * (N : ℝ) * β * ε ^ d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg N))
            hβ_pos.le) (pow_nonneg hε_pos.le d)
      have hneg : -c' * (N : ℝ) * β * ε ^ d ≤ -c * (N : ℝ) * β * ε ^ d := by
        simpa only [neg_mul] using neg_le_neg hexp
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (Nat.cast_nonneg N)
    have hc_u_le : C_u * (N : ℝ) * Real.exp (-c_u * (N : ℝ) * τ_u ^ d) ≤
        C_u * (N : ℝ) * Real.exp (-c * (N : ℝ) * β * ε ^ d) := by
      have hc1 : c ≤ c_p_u := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : c * (N : ℝ) * β * ε ^ d ≤ c_u * (N : ℝ) * τ_u ^ d :=
        calc c * (N : ℝ) * β * ε ^ d
            ≤ c_p_u * (N : ℝ) * 1 * ε ^ d :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N)) hβ_le
                  hβ_pos.le (by positivity)) (pow_nonneg hε_pos.le d)
          _ = c_u * (N : ℝ) * (min 1 (τ₁_u ^ d) * ε ^ d) := by dsimp [c_p_u]; ring
          _ ≤ c_u * (N : ℝ) * τ_u ^ d :=
              mul_le_mul_of_nonneg_left hτ_u_ge (mul_nonneg hc_u.le (Nat.cast_nonneg N))
      have hneg : -c_u * (N : ℝ) * τ_u ^ d ≤ -c * (N : ℝ) * β * ε ^ d := by
        simpa only [neg_mul] using neg_le_neg h1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg)
        (mul_nonneg hC_u.le (Nat.cast_nonneg N))
    have hc_l_le : C_l * (N : ℝ) * Real.exp (-c_l * (N : ℝ) * β * τ_l ^ d) ≤
        C_l * (N : ℝ) * Real.exp (-c * (N : ℝ) * β * ε ^ d) := by
      have hc1 : c ≤ c_p_l := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : c * (N : ℝ) * β * ε ^ d ≤ c_l * (N : ℝ) * β * τ_l ^ d :=
        calc c * (N : ℝ) * β * ε ^ d
            ≤ c_p_l * (N : ℝ) * β * ε ^ d :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
                  hβ_pos.le) (pow_nonneg hε_pos.le d)
          _ = c_l * (N : ℝ) * β * (min 1 (τ₁_l ^ d) * ε ^ d) := by dsimp [c_p_l]; ring
          _ ≤ c_l * (N : ℝ) * β * τ_l ^ d :=
              mul_le_mul_of_nonneg_left hτ_l_ge
                (mul_nonneg (mul_nonneg hc_l.le (Nat.cast_nonneg N)) hβ_pos.le)
      have hneg : -c_l * (N : ℝ) * β * τ_l ^ d ≤ -c * (N : ℝ) * β * ε ^ d := by
        simpa only [neg_mul] using neg_le_neg h1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg)
        (mul_nonneg hC_l.le (Nat.cast_nonneg N))
    have hc_d1 : (Fintype.card (Fin d) : ℝ) = d := by rw [Fintype.card_fin]
    have hc_d2 : (Fintype.card (Fin d × Fin d) : ℝ) = (d : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; norm_cast; ring
    have hc0_le : c ≤ c₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hc1_le : c ≤ c₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hc2_le : c ≤ c₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hC_ge : C_prob ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h0 := mul_le_mul_of_nonneg_left (hc_le hc0_le) (by positivity : 0 ≤ C_b0)
    have h1 := mul_le_mul_of_nonneg_left (hc_le hc1_le) (by positivity : 0 ≤ (d : ℝ) * C_b1)
    have h2 := mul_le_mul_of_nonneg_left (hc_le hc2_le) (by positivity : 0 ≤ (d : ℝ) ^ 2 * C_b2)
    have hsum : C_b0 * N * Real.exp (-c₀ * N * β * ε ^ d) +
        (d : ℝ) * (C_b1 * N * Real.exp (-c₁ * N * β * ε ^ d)) +
        (d : ℝ) ^ 2 * (C_b2 * N * Real.exp (-c₂ * N * β * ε ^ d)) +
        C_u * N * Real.exp (-c_u * N * τ_u ^ d) +
        C_l * N * Real.exp (-c_l * N * β * τ_l ^ d) ≤ C * N * Real.exp (-c * N * β * ε ^ d) := by
      have hprob_sum : C_prob * N * Real.exp (-c * N * β * ε ^ d) ≤
          C * N * Real.exp (-c * N * β * ε ^ d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg N))
          (Real.exp_pos _).le
      dsimp [C_prob] at hprob_sum; linarith
    rw [hc_d1, hc_d2] at hE_all_prob
    dsimp only [C_b0, C_b1, C_b2] at hsum; linarith
  · intro ω hω _mem i hi_int
    rcases hω with ⟨⟨⟨⟨h0, h1⟩, h2⟩, hu⟩, hl⟩
    have hiΩ : samplePoints ω i ∈ Ω := interiorRegion_subset Ω (2 * ε - r) hi_int
    have hr_half : r ≤ ε / 2 := hr1.trans (min_le_left _ _)
    have hr_sqrtβ : r ≤ ε * Real.sqrt β := hr1.trans (min_le_right _ _)
    have hdeg_diff_D : |nodeDegree η ε (samplePoints ω) i -
        etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ D_deg * N * Real.sqrt β := by
      have hbern0 := hE₀_good ω h0 i hi_int
      have hnd_eq : nodeDegree η ε (samplePoints ω) i =
          ∑ j : Fin N, (ε ^ d)⁻¹ * η (‖(ω i).1 - (ω j).1‖ / ε) * 1 := by
        simp [samplePoints_apply]
      rw [← hnd_eq] at hbern0
      have hker0 := hm0_ker hε_pos hε_le hr0 hr_half (samplePoints ω i) hiΩ hi_int.2
      have hsum_err : ε + r / ε ≤ 2 * Real.sqrt β := by
        have hrε : r / ε ≤ Real.sqrt β := (div_le_iff₀ hε_pos).mpr (by linarith [hr_sqrtβ])
        linarith [hε_le_sqrtβ]
      have hker0_N : |(N : ℝ) * (∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) * 1 * ρ y) -
          etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ 2 * C_m0 * N * Real.sqrt β := by
        simp only [mul_one]
        rw [show (N : ℝ) * (∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) * ρ y) -
            etaMassConst (d := d) η * N * ρ (samplePoints ω i) =
            (N : ℝ) * ((∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) * ρ y) -
              etaMassConst (d := d) η * ρ (samplePoints ω i)) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        exact (mul_le_mul_of_nonneg_left (hker0.trans (mul_le_mul_of_nonneg_left hsum_err hC_m0.le))
          (Nat.cast_nonneg N)).trans_eq (by ring)
      have hbern0' : |nodeDegree η ε (samplePoints ω) i -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) * 1 * ρ y| ≤
          (N : ℝ) * Real.sqrt β := by simpa [samplePoints_apply] using hbern0
      have htri := (abs_sub_le (nodeDegree η ε (samplePoints ω) i)
        ((N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) * 1 * ρ y)
        (etaMassConst (d := d) η * N * ρ (samplePoints ω i))).trans (add_le_add hbern0' hker0_N)
      linarith [show (N : ℝ) * Real.sqrt β + 2 * C_m0 * N * Real.sqrt β =
        D_deg * N * Real.sqrt β by dsimp [D_deg]; ring]
    have hdeg_diff : |nodeDegree η ε (samplePoints ω) i -
        etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β :=
      hdeg_diff_D.trans (by
        have hD_le_C : D_deg ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD_le_C (Nat.cast_nonneg N)) hsqrtβ_pos.le)
    have hcN : c * N ≤ nodeDegree η ε (samplePoints ω) i := by
      have hsub_sum : ((ballSubsetCount (samplePoints ω) Finset.univ τ_u i : ℕ) : ℝ) * (ε ^ d)⁻¹ ≤
          nodeDegree η ε (samplePoints ω) i := by
        rw [nodeDegree_def, ballSubsetCount_def, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hdist
        · simpa using rawWeight_ge_inv_pow_of_le hη hε_pos (samplePoints ω)
            (hdist.trans (min_le_left _ _))
        · simpa using rawWeight_nonneg hη hε_pos (samplePoints ω) i j
      have hc1 : c ≤ c_deg_u :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((min_le_right _ _).trans (min_le_left _ _))
      calc c * (N : ℝ) ≤ c_deg_u * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N)
        _ = C₁_u * (N : ℝ) * (min 1 (τ₁_u ^ d) * ε ^ d) * (ε ^ d)⁻¹ := by
            dsimp [c_deg_u]; field_simp [pow_ne_zero d hε_pos.ne']
        _ ≤ (C₁_u * (N : ℝ) * τ_u ^ d) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_u_ge (mul_nonneg hC₁_u.le (Nat.cast_nonneg N)))
              (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ ((ballSubsetCount (samplePoints ω) Finset.univ τ_u i : ℕ) : ℝ) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (hEu_good ω hu i).1 (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ nodeDegree η ε (samplePoints ω) i := hsub_sum
    have hcNβ : c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i := by
      have hsub_sum : ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ_l i : ℕ) : ℝ) *
            (ε ^ d)⁻¹ ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i := by
        rw [labeledDegree_def, ballSubsetCount_def, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hdist
        · simpa using rawWeight_ge_inv_pow_of_le hη hε_pos (samplePoints ω)
            (hdist.trans (min_le_left _ _))
        · simpa using rawWeight_nonneg hη hε_pos (samplePoints ω) i j
      have hc1 : c ≤ c_deg_l :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((min_le_right _ _).trans (min_le_right _ _))
      calc c * (N : ℝ) * β ≤ c_deg_l * (N : ℝ) * β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
              hβ_pos.le
        _ = C₁_l * (N : ℝ) * β * (min 1 (τ₁_l ^ d) * ε ^ d) * (ε ^ d)⁻¹ := by
            dsimp [c_deg_l]; field_simp [pow_ne_zero d hε_pos.ne']
        _ ≤ (C₁_l * (N : ℝ) * β * τ_l ^ d) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_l_ge
                (mul_nonneg (mul_nonneg hC₁_l.le (Nat.cast_nonneg N)) hβ_pos.le))
              (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ_l i : ℕ) : ℝ) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (hl i) (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i := hsub_sum
    refine ⟨hdeg_diff, hcN, hcNβ, fun φ hφ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · exact i.elim0
    have hdeg_upper : nodeDegree η ε (samplePoints ω) i ≤ D_0 * N := by
      have hρ_le_i : ρ (samplePoints ω i) ≤ M_ρ := hρ_le _ hiΩ
      have hmass_nn : 0 ≤ etaMassConst (d := d) η := etaMassConst_nonneg hη.1
      have h1 : nodeDegree η ε (samplePoints ω) i ≤
          etaMassConst (d := d) η * N * ρ (samplePoints ω i) + D_deg * N * Real.sqrt β := by
        linarith [(abs_le.mp hdeg_diff_D).2]
      have h2 : etaMassConst (d := d) η * N * ρ (samplePoints ω i) ≤
          etaMassConst (d := d) η * M_ρ * N :=
        (mul_le_mul_of_nonneg_left hρ_le_i (mul_nonneg hmass_nn (Nat.cast_nonneg N))).trans_eq
          (by ring)
      have hD0 : 0 ≤ D_deg := by dsimp [D_deg]; positivity
      have h3 : D_deg * N * Real.sqrt β ≤ D_deg * N :=
        (mul_le_mul_of_nonneg_left hsqrtβ_le (mul_nonneg hD0 (Nat.cast_nonneg N))).trans_eq
          (mul_one _)
      exact (h1.trans (add_le_add h2 h3)).trans_eq (by dsimp only [D_0]; ring)
    have h1_bd : ∀ k : Fin d, |∑ j : Fin N,
        rawWeight η ε (samplePoints ω) i j * (samplePoints ω j k - samplePoints ω i k)| ≤
        D_1 * N * ε * Real.sqrt β := fun k ↦ by
      have hbern1 : |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
            (samplePoints ω j k - samplePoints ω i k) -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
            (y k - samplePoints ω i k) * ρ y| ≤ (N : ℝ) * ε * Real.sqrt β := by
        simpa [rawWeight_def, samplePoints_apply] using
          (hE₁_spec k).2.2 ω (Set.mem_iInter.mp h1 k) i hi_int
      have hker1 := hm1_ker hε_pos hε_le hr0 hr_half (samplePoints ω i) hiΩ hi_int.2 k
      have hpd_bd : |partialDeriv k ρ (samplePoints ω i)| ≤ M_ρ :=
        (abs_partialDeriv_le_norm_fderiv k ρ (samplePoints ω i)).trans
          (by simpa [norm_iteratedFDeriv_one] using hρ_bd1 1 le_rfl (samplePoints ω i) hiΩ)
      have herr_1 : ε ^ 2 * (ε + r / ε ^ 2) ≤ 2 * ε * Real.sqrt β := by
        have hsplit : ε ^ 2 * (ε + r / ε ^ 2) = ε ^ 3 + r := by field_simp [hε_pos.ne']
        have hε3 : ε ^ 3 ≤ ε * Real.sqrt β :=
          calc ε ^ 3 = (ε * ε) * ε := by ring
            _ ≤ (1 * ε) * Real.sqrt β :=
                mul_le_mul (mul_le_mul_of_nonneg_right hε_le hε_pos.le) hε_le_sqrtβ
                  hε_pos.le (by positivity)
            _ = ε * Real.sqrt β := by ring
        linarith [hsplit, hr_sqrtβ]
      have hmain_1 : |ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ (samplePoints ω i)| ≤
          |etaSecondMoment (d := d) η| * M_ρ * ε * Real.sqrt β := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        have hε2 : ε ^ 2 ≤ ε * Real.sqrt β :=
          calc ε ^ 2 = ε * ε := by ring
            _ ≤ ε * Real.sqrt β := mul_le_mul_of_nonneg_left hε_le_sqrtβ hε_pos.le
        calc ε ^ 2 * |etaSecondMoment (d := d) η| * |partialDeriv k ρ (samplePoints ω i)|
            ≤ (ε * Real.sqrt β) * |etaSecondMoment (d := d) η| * M_ρ := by gcongr
          _ = |etaSecondMoment (d := d) η| * M_ρ * ε * Real.sqrt β := by ring
      have hm1_bd : |∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
          (y k - samplePoints ω i k) * ρ y| ≤
          (|etaSecondMoment (d := d) η| * M_ρ + 2 * C_m1) * ε * Real.sqrt β := by
        calc |∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
              (y k - samplePoints ω i k) * ρ y|
            = |((∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                  (y k - samplePoints ω i k) * ρ y) -
                ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ (samplePoints ω i)) +
                ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ (samplePoints ω i)| :=
                congrArg abs (sub_add_cancel _ _).symm
          _ ≤ |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                  (y k - samplePoints ω i k) * ρ y) -
                ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ (samplePoints ω i)| +
                |ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ (samplePoints ω i)| :=
                abs_add_le _ _
          _ ≤ C_m1 * (ε ^ 2 * (ε + r / ε ^ 2)) +
                |etaSecondMoment (d := d) η| * M_ρ * ε * Real.sqrt β :=
                add_le_add (hker1.trans_eq (mul_assoc _ _ _)) hmain_1
          _ ≤ C_m1 * (2 * ε * Real.sqrt β) +
                |etaSecondMoment (d := d) η| * M_ρ * ε * Real.sqrt β :=
                add_le_add (mul_le_mul_of_nonneg_left herr_1 hC_m1.le) le_rfl
          _ = (|etaSecondMoment (d := d) η| * M_ρ + 2 * C_m1) * ε * Real.sqrt β := by ring
      have hN_m1 : |(N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
          (y k - samplePoints ω i k) * ρ y| ≤
          (|etaSecondMoment (d := d) η| * M_ρ + 2 * C_m1) * N * ε * Real.sqrt β := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        exact (mul_le_mul_of_nonneg_left hm1_bd (Nat.cast_nonneg N)).trans_eq (by ring)
      calc |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
            (samplePoints ω j k - samplePoints ω i k)|
          = |(∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
                (samplePoints ω j k - samplePoints ω i k) -
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                (y k - samplePoints ω i k) * ρ y) +
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                (y k - samplePoints ω i k) * ρ y| := congrArg abs (sub_add_cancel _ _).symm
        _ ≤ |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
                (samplePoints ω j k - samplePoints ω i k) -
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                (y k - samplePoints ω i k) * ρ y| +
              |(N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                (y k - samplePoints ω i k) * ρ y| := abs_add_le _ _
        _ ≤ (N : ℝ) * ε * Real.sqrt β +
              (|etaSecondMoment (d := d) η| * M_ρ + 2 * C_m1) * N * ε * Real.sqrt β :=
              add_le_add hbern1 hN_m1
        _ = D_1 * N * ε * Real.sqrt β := by dsimp only [D_1]; ring
    have h2_bd : ∀ k l : Fin d, |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
        ((samplePoints ω j k - samplePoints ω i k) * (samplePoints ω j l - samplePoints ω i l))| ≤
        D_2 * N * ε ^ 2 := fun k l ↦ by
      have hbern2 : |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
            ((samplePoints ω j k - samplePoints ω i k) *
              (samplePoints ω j l - samplePoints ω i l)) -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
            ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| ≤ (N : ℝ) * ε ^ 2 :=
        calc |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
              ((samplePoints ω j k - samplePoints ω i k) *
                (samplePoints ω j l - samplePoints ω i l)) -
            (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
              ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y|
            ≤ (N : ℝ) * ε ^ 2 * Real.sqrt β := by
              simpa [rawWeight_def, samplePoints_apply] using
                (hE₂_spec (k, l)).2.2 ω (Set.mem_iInter.mp h2 (k, l)) i hi_int
          _ ≤ (N : ℝ) * ε ^ 2 := mul_le_of_le_one_right (by positivity) hsqrtβ_le
      have hm₂_bd : |∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
          ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| ≤ 4 * vol2 * ε ^ 2 :=
        (abs_integral_kernel_w_mul_rho_le hη hΩ hρ_abs hε_pos (W := 4 * ε ^ 2) (by positivity)
          (fun x₀ y ↦ (y k - x₀ k) * (y l - x₀ l)) (fun x₀ y hdist ↦ by
            have h1 : |y k - x₀ k| ≤ 2 * ε :=
              (PiLp.norm_apply_le (y - x₀) k).trans (by rw [norm_sub_rev]; exact hdist.le)
            have h2 : |y l - x₀ l| ≤ 2 * ε :=
              (PiLp.norm_apply_le (y - x₀) l).trans (by rw [norm_sub_rev]; exact hdist.le)
            rw [abs_mul]
            exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
          (samplePoints ω i)).trans_eq (by dsimp [vol2]; ring)
      have hN_m2 : |(N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
          ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| ≤
          4 * vol2 * N * ε ^ 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        exact (mul_le_mul_of_nonneg_left hm₂_bd (Nat.cast_nonneg N)).trans_eq (by ring)
      calc |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
            ((samplePoints ω j k - samplePoints ω i k) * (samplePoints ω j l - samplePoints ω i l))|
          = |(∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
                ((samplePoints ω j k - samplePoints ω i k) *
                  (samplePoints ω j l - samplePoints ω i l)) -
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y) +
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| :=
              congrArg abs (sub_add_cancel _ _).symm
        _ ≤ |∑ j : Fin N, rawWeight η ε (samplePoints ω) i j *
                ((samplePoints ω j k - samplePoints ω i k) *
                  (samplePoints ω j l - samplePoints ω i l)) -
              (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| +
              |(N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖samplePoints ω i - y‖ / ε) *
                ((y k - samplePoints ω i k) * (y l - samplePoints ω i l)) * ρ y| :=
              abs_add_le _ _
        _ ≤ (N : ℝ) * ε ^ 2 + 4 * vol2 * N * ε ^ 2 := add_le_add hbern2 hN_m2
        _ = D_2 * N * ε ^ 2 := by dsimp only [D_2]; ring
    have hmass_nn : 0 ≤ etaMassConst (d := d) η := etaMassConst_nonneg hη.1
    have hD0_nn : 0 ≤ D_0 := by dsimp [D_0, D_deg]; positivity
    have hD2_nn : 0 ≤ D_2 := by dsimp [D_2]; positivity
    have hlap := abs_div_graphLaplacian_sub_continuumLaplacian_le hΩ hΩS hS_bdd hη hC_L
      hε_pos hε_le hβ.1 hN_pos hiΩ (hseg (samplePoints ω i) hi_int) hdeg_upper h1_bd h2_bd
      hD0_nn hD2_nn hC_L_pos.le hφ
    have hD_lap_le_C : D_lap ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc3 := c3Norm_nonneg S φ
    exact hlap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_lap_le_C hc3)
      (div_nonneg hsqrtβ_pos.le hε_pos.le))

/-- Margin variant of `lemma_app_iidAss` on `interiorRegion Ω (2 * ε - r)` with $C^3$ test
functions measured on `Metric.thickening 1 Ω`. -/
theorem lemma_app_iidAss_margin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (N : ℕ) {ε β r : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) (1 / 2) → β ∈ Set.Icc (ε ^ 2) 1 →
      0 ≤ r → r ≤ min (ε / 2) (ε * Real.sqrt β) →
        (sampleMeasure (densityMeasure Ω ρ) β N).real
          {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
              |nodeDegree η ε (samplePoints ω) i -
                etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
              c * N ≤ nodeDegree η ε (samplePoints ω) i) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
              c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
              ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure (Metric.thickening 1 Ω) φ →
                |(1 / ((N : ℝ) * ε ^ 2)) *
                    graphLaplacian η ε (samplePoints ω) (fun k ↦ φ (samplePoints ω k)) i -
                  continuumLaplacian η ρ φ (samplePoints ω i)| ≤
                  C * c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε))} ≥
          1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  obtain ⟨C, hC, c, hc, hcC, hcore⟩ := lemma_app_iidAss_core hΩ hρ hη
  refine ⟨C, hC, c, hc, hcC, fun N {ε β r} hε hβ hr0 hr1 ↦ ?_⟩
  have hseg : ∀ x ∈ interiorRegion Ω (2 * ε - r), Metric.ball x (2 * ε) ⊆ Metric.thickening 1 Ω :=
    fun x hx y hy ↦ by
      rw [Metric.thickening_eq_biUnion_ball]
      refine Set.mem_biUnion (interiorRegion_subset Ω (2 * ε - r) hx) ?_
      rw [Metric.mem_ball, dist_comm] at hy ⊢; linarith [hε.2]
  obtain ⟨E_good, -, hE_prob, hE_good⟩ := hcore (Metric.thickening 1 Ω) (subset_thickening_one Ω)
    (thickening_one_isBounded hΩ.isBounded) N ⟨hε.1, hε.2.trans (by norm_num)⟩ hβ hr0 hr1 hseg
  let μ := densityMeasure Ω ρ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨(sq_nonneg ε).trans hβ.1, hβ.2⟩
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have hinter : (sampleMeasure μ β N).real
      ({ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_good) =
      (sampleMeasure μ β N).real E_good := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_samplePoints_mem hΩ ρ hβ_Icc] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  have hsub : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_good ⊆
      {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
          |nodeDegree η ε (samplePoints ω) i -
            etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
          c * N ≤ nodeDegree η ε (samplePoints ω) i) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
          c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) →
          ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure (Metric.thickening 1 Ω) φ →
            |(1 / ((N : ℝ) * ε ^ 2)) *
                graphLaplacian η ε (samplePoints ω) (fun k ↦ φ (samplePoints ω k)) i -
              continuumLaplacian η ρ φ (samplePoints ω i)| ≤
              C * c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε))} :=
    fun ω ⟨hmem, hω⟩ ↦
      ⟨hmem, fun i hi ↦ (hE_good ω hω hmem i hi).1, fun i hi ↦ (hE_good ω hω hmem i hi).2.1,
        fun i hi ↦ (hE_good ω hω hmem i hi).2.2.1, fun i hi ↦ (hE_good ω hω hmem i hi).2.2.2⟩
  exact hE_prob.trans (by rw [← hinter]; exact measureReal_mono hsub (measure_ne_top _ _))

/-- High-probability concentration for the unperturbed random geometric graph quantities
(`nodeDegree`, `labeledDegree`, and uniform $C^3(\overline{\Omega})$ graph Laplacian
consistency) on $\Omega_N \setminus \partial_{2\varepsilon}\Omega$. -/
theorem lemma_app_iidAss {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (N : ℕ) {ε β : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Icc (ε ^ 2) 1 →
        (sampleMeasure (densityMeasure Ω ρ) β N).real
          {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
              |nodeDegree η ε (samplePoints ω) i -
                etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
              c * N ≤ nodeDegree η ε (samplePoints ω) i) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
              c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i) ∧
            (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
              ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
                |(1 / ((N : ℝ) * ε ^ 2)) *
                    graphLaplacian η ε (samplePoints ω) (fun k ↦ φ (samplePoints ω k)) i -
                  continuumLaplacian η ρ φ (samplePoints ω i)| ≤
                  C * c3Norm Ω φ * (Real.sqrt β / ε))} ≥
          1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  obtain ⟨C, hC, c, hc, hcC, hcore⟩ := lemma_app_iidAss_core hΩ hρ hη
  refine ⟨C, hC, c, hc, hcC, fun N {ε β} hε hβ ↦ ?_⟩
  have hseg : ∀ x ∈ interiorRegion Ω (2 * ε - 0), Metric.ball x (2 * ε) ⊆ Ω := fun x hx ↦
    ball_subset_of_mem_interiorRegion hΩ (by simpa using hx)
  obtain ⟨E_good, -, hE_prob, hE_good⟩ := hcore Ω Subset.rfl hΩ.isBounded N hε hβ le_rfl
    (le_min (div_nonneg hε.1.le zero_le_two) (mul_nonneg hε.1.le (Real.sqrt_nonneg _))) hseg
  let μ := densityMeasure Ω ρ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨(sq_nonneg ε).trans hβ.1, hβ.2⟩
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have hinter : (sampleMeasure μ β N).real
      ({ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_good) =
      (sampleMeasure μ β N).real E_good := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_samplePoints_mem hΩ ρ hβ_Icc] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  have hsub : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_good ⊆
      {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
          |nodeDegree η ε (samplePoints ω) i -
            etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤ C * N * Real.sqrt β) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
          c * N ≤ nodeDegree η ε (samplePoints ω) i) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
          c * N * β ≤ labeledDegree η ε (samplePoints ω) (sampleLabels ω) i) ∧
        (∀ i, samplePoints ω i ∈ interiorRegion Ω (2 * ε) →
          ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
            |(1 / ((N : ℝ) * ε ^ 2)) *
                graphLaplacian η ε (samplePoints ω) (fun k ↦ φ (samplePoints ω k)) i -
              continuumLaplacian η ρ φ (samplePoints ω i)| ≤
              C * c3Norm Ω φ * (Real.sqrt β / ε))} :=
    fun ω ⟨hmem, hω⟩ ↦
      ⟨hmem, fun i hi ↦ (hE_good ω hω hmem i (by simpa using hi)).1,
        fun i hi ↦ (hE_good ω hω hmem i (by simpa using hi)).2.1,
        fun i hi ↦ (hE_good ω hω hmem i (by simpa using hi)).2.2.1,
        fun i hi ↦ (hE_good ω hω hmem i (by simpa using hi)).2.2.2⟩
  exact hE_prob.trans (by rw [← hinter]; exact measureReal_mono hsub (measure_ne_top _ _))

end IIDConcentration


end Papers.arxiv_2104_10837
