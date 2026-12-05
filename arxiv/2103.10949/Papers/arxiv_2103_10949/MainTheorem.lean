module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ofir Lindenbaum and Stefan Steinerberger, "Refined Least Squares for Support Recovery",
arXiv:2103.10949 (v1), https://arxiv.org/abs/2103.10949. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_10949.GaussianWishartMoments
public import Papers.arxiv_2103_10949.MarchenkoPasturIntegral

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Expected Pseudoinverse Noise Error and Asymptotic Scaling (Main Theorem)

This module formalizes Section 2.3 (Main Theorem) and the joint expectation and asymptotic
steps of Section 4 of Ofir Lindenbaum and Stefan Steinerberger, *"Refined Least Squares for
Support Recovery"* (`arXiv:2103.10949v1`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Papers.arxiv_2103_10949.GaussianWishartMoments`
and `Papers.arxiv_2103_10949.MarchenkoPasturIntegral` with canonical upstream probability laws
`ProbabilityTheory.iidStdGaussian` and `TauCeti.Probability.stdGaussianMatrix`:

1. **Comparison with the Marchenko–Pastur inverse moment (`Arxiv.tex` line 261)**: combining the
   exact trace and singular-value inverse-Wishart expectations from
   `Papers.arxiv_2103_10949.GaussianWishartMoments` with the closed-form Marchenko–Pastur
   quadrature from `Papers.arxiv_2103_10949.MarchenkoPasturIntegral`, we compute the finite-sample
   ratios `expected_inv_singular_val_sq_div_marchenkoPastur` and
   `expected_mean_inv_sq_singularValues_div_marchenkoPastur` (equal to `(d - n) / (d - n - 1)` for
   `1 ≤ n`, `n + 2 ≤ d`) and prove that the singular-value ratio converges to `1` as `N → ∞` with
   `N / D → λ ∈ (0, 1)` (`tendsto_expected_mean_inv_sq_singularValues_div_marchenkoPastur`).
2. **Joint `(X, ω)` moments and finite-sample two-sided bounds**: integrating over
   `ω ~ ProbabilityTheory.iidStdGaussian n` via Fubini's theorem
   (`MeasureTheory.integral_prod_symm`) yields the exact second and fourth joint moments
   `expected_sq_pinv_observation_error` (`= n / (d - n - 1)`) and
   `expected_pow_four_pinv_observation_error` (`= n (n + 2) / ((d - n - 1)(d - n - 3))`) as well
   as sharp two-sided finite-sample bounds on `𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂`
   (`expected_pinv_observation_error_bounds`).
3. **Asymptotic scaling theorem and concrete witness (`Arxiv.tex` lines 156–160)**: for any
   dimension sequences `N, D : ℕ → ℕ` with `N k → ∞` and `N k / D k → λ ∈ (0, 1)` and any true
   signals `θ k : Fin (D k) → ℝ`,
   `𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂ / √(N / (D - N)) → 1`
   (`tendsto_expected_pinv_observation_error_div_sqrt` and
   `tendsto_expected_pinv_observation_error_fixed_ratio`), accompanied by the concrete
   non-degenerate witness `tendsto_expected_pinv_observation_error_witness`.

## Main declarations

- `expected_inv_singular_val_sq_div_marchenkoPastur`,
  `expected_mean_inv_sq_singularValues_div_marchenkoPastur`,
  `tendsto_expected_mean_inv_sq_singularValues_div_marchenkoPastur`: finite-sample and asymptotic
  comparison of `𝔼_X ((1 / N) ∑ i, σᵢ⁻²)` against `(1 / D) ∫_{(0, ∞)} f_{N/D}(x) / x dx`.
- `expected_sq_pinv_observation_error`, `expected_pow_four_pinv_observation_error`,
  `expected_pinv_observation_error_bounds`: joint `(X, ω)` moments and finite-sample two-sided
  bounds on `𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂`.
- `tendsto_expected_pinv_observation_error_div_sqrt`,
  `tendsto_expected_pinv_observation_error_fixed_ratio`,
  `tendsto_expected_pinv_observation_error_witness`: asymptotic scaling of the expected
  pseudoinverse noise error and its non-degenerate witness.

## Source correspondence

- `Arxiv.tex` (`arXiv:2103.10949v1`):
  - Section 2.3 (`lines 153–160`): `tendsto_expected_pinv_observation_error_div_sqrt`,
    `tendsto_expected_pinv_observation_error_fixed_ratio`,
    `tendsto_expected_pinv_observation_error_witness`.
  - Section 4 (`lines 259–261`): `expected_inv_singular_val_sq_div_marchenkoPastur`,
    `expected_mean_inv_sq_singularValues_div_marchenkoPastur`,
    `tendsto_expected_mean_inv_sq_singularValues_div_marchenkoPastur`,
    `expected_sq_pinv_observation_error`, `expected_pow_four_pinv_observation_error`,
    `expected_pinv_observation_error_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2103_10949

private instance instIsProbabilityMeasureIidStdGaussian (n : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.iidStdGaussian n) := by
  unfold ProbabilityTheory.iidStdGaussian
  infer_instance

/-! ### Comparison with the Marchenko–Pastur inverse moment -/

section MarchenkoPasturComparison

/-- **Comparison with the Marchenko–Pastur inverse moment.** For `1 ≤ n` and `n + 2 ≤ d`, the
normalized expected trace `(1 / n) 𝔼_X tr((X Xᵀ)⁻¹)` divided by the Marchenko–Pastur integral
`(1 / d) ∫_{(0, ∞)} f_{n/d}(x) / x dx` equals `(d - n) / (d - n - 1)`. -/
theorem expected_inv_singular_val_sq_div_marchenkoPastur {n d : ℕ} (hn : 1 ≤ n)
    (hnd : n + 2 ≤ d) :
    ((n : ℝ)⁻¹ * ∫ X, (X * Xᵀ)⁻¹.trace ∂TauCeti.Probability.stdGaussianMatrix n d) /
        ((d : ℝ)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ),
            ProbabilityTheory.marchenkoPasturDensity ((n : ℝ) / (d : ℝ)) x / x) =
      ((d : ℝ) - (n : ℝ)) / ((d : ℝ) - (n : ℝ) - 1) := by
  rw [integral_trace_inv_mul_transpose_stdGaussianMatrix hnd,
    integral_marchenkoPasturDensity_natRatio_eq_div_sub (by omega) (by omega)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcast : (n : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hnd
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsub0 : (d : ℝ) - (n : ℝ) ≠ 0 := by linarith
  have hsub1 : (d : ℝ) - (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **Singular-value comparison with the Marchenko–Pastur inverse moment (`Arxiv.tex` line 261).**
For `1 ≤ n` and `n + 2 ≤ d`, the expected normalized inverse squared singular value
`𝔼_X ((1 / n) ∑ i : Fin n, σᵢ⁻²)` divided by `(1 / d) ∫_{(0, ∞)} f_{n/d}(x) / x dx` equals
`(d - n) / (d - n - 1)`. -/
theorem expected_mean_inv_sq_singularValues_div_marchenkoPastur {n d : ℕ} (hn : 1 ≤ n)
    (hnd : n + 2 ≤ d) :
    (∫ X, (n : ℝ)⁻¹ *
        ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix n d) /
        ((d : ℝ)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ),
            ProbabilityTheory.marchenkoPasturDensity ((n : ℝ) / (d : ℝ)) x / x) =
      ((d : ℝ) - (n : ℝ)) / ((d : ℝ) - (n : ℝ) - 1) := by
  rw [integral_mean_inv_sq_singularValues hn hnd,
    integral_marchenkoPasturDensity_natRatio_eq_div_sub (by omega) (by omega)]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcast : (n : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hnd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsub0 : (d : ℝ) - (n : ℝ) ≠ 0 := by linarith
  have hsub1 : (d : ℝ) - (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private theorem eventually_dim_and_tendsto_sub
    {N D : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hND : Filter.Tendsto (fun k ↦ (N k : ℝ) / (D k : ℝ)) Filter.atTop (nhds lam)) :
    (∀ᶠ k in Filter.atTop, 1 ≤ N k ∧ N k + 4 ≤ D k) ∧
      Filter.Tendsto (fun k ↦ (D k : ℝ) - (N k : ℝ)) Filter.atTop Filter.atTop := by
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have hN_real : Filter.Tendsto (fun k ↦ (N k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hev_ratio : ∀ᶠ k in Filter.atTop,
      lam / 2 < (N k : ℝ) / (D k : ℝ) ∧ (N k : ℝ) / (D k : ℝ) < (1 + lam) / 2 :=
    (hND.eventually (lt_mem_nhds (by linarith))).and
      (hND.eventually (gt_mem_nhds (by linarith)))
  have hev_N : ∀ᶠ k in Filter.atTop, 1 ≤ N k ∧ (8 : ℝ) / (1 - lam) + 8 ≤ (N k : ℝ) :=
    (hN.eventually_ge_atTop 1).and (hN_real.eventually_ge_atTop ((8 : ℝ) / (1 - lam) + 8))
  have hev_dim : ∀ᶠ k in Filter.atTop, 1 ≤ N k ∧ N k + 4 ≤ D k := by
    filter_upwards [hev_ratio, hev_N] with k ⟨hr1, hr2⟩ ⟨hNk1, hNk_big⟩
    refine ⟨hNk1, ?_⟩
    have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (by omega)
    have hDk_pos : (0 : ℝ) < D k := by
      by_contra hle
      push Not at hle
      have hDk0 : (D k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [hDk0, div_zero] at hr1
      linarith
    have hlt1 : (N k : ℝ) < (1 + lam) / 2 * (D k : ℝ) := (div_lt_iff₀ hDk_pos).mp hr2
    have h1lam : 0 < 1 - lam := by linarith
    have hdiff : (4 : ℝ) ≤ (D k : ℝ) - (N k : ℝ) := by
      have h1 : 2 * (N k : ℝ) < (1 + lam) * (D k : ℝ) := by linarith
      have h2 : (1 - lam) * (N k : ℝ) < (1 + lam) * ((D k : ℝ) - (N k : ℝ)) := by linarith
      have hdiv : 8 / (1 - lam) ≤ (N k : ℝ) := by linarith
      have h3 : 8 ≤ (N k : ℝ) * (1 - lam) := (div_le_iff₀ h1lam).mp hdiv
      nlinarith
    exact_mod_cast (by linarith : (N k : ℝ) + 4 ≤ (D k : ℝ))
  have hDN : Filter.Tendsto (fun k ↦ (D k : ℝ) / (N k : ℝ)) Filter.atTop (nhds lam⁻¹) := by
    have hinv := hND.inv₀ hlam0.ne'
    refine hinv.congr' ?_
    filter_upwards with k
    rw [inv_div]
  have hD_sub_N : Filter.Tendsto (fun k ↦ (D k : ℝ) - (N k : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : 1 < lam⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
    have hpos : 0 < (lam⁻¹ - 1) / 2 := half_pos (sub_pos.mpr h1)
    have hev_ge : ∀ᶠ k in Filter.atTop, (lam⁻¹ - 1) / 2 ≤ (D k : ℝ) / (N k : ℝ) - 1 :=
      ((hDN.sub tendsto_const_nhds).eventually
        (lt_mem_nhds (by linarith : (lam⁻¹ - 1) / 2 < lam⁻¹ - 1))).mono fun _ h ↦ h.le
    have hlin : Filter.Tendsto (fun k ↦ (N k : ℝ) * ((lam⁻¹ - 1) / 2))
        Filter.atTop Filter.atTop :=
      hN_real.atTop_mul_const hpos
    refine tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [hev_dim, hev_ge] with k ⟨hNk1, _⟩ hge
    have hNk_nonneg : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
    have hNk_ne : (N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    calc (N k : ℝ) * ((lam⁻¹ - 1) / 2)
        ≤ (N k : ℝ) * ((D k : ℝ) / (N k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hge hNk_nonneg
      _ = (D k : ℝ) - (N k : ℝ) := by field_simp
  exact ⟨hev_dim, hD_sub_N⟩

/-- **Asymptotic Marchenko–Pastur comparison for inverse squared singular values (`Arxiv.tex` line
261).** For any dimension sequences `N, D : ℕ → ℕ` with `N k → ∞` and `N k / D k → λ ∈ (0, 1)`,
`(𝔼_X ((1 / N) ∑ i : Fin N, σᵢ⁻²)) / ((1 / D) ∫_{(0, ∞)} f_{N/D}(x) / x dx) → 1`. -/
theorem tendsto_expected_mean_inv_sq_singularValues_div_marchenkoPastur
    {N D : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hND : Filter.Tendsto (fun k ↦ (N k : ℝ) / (D k : ℝ)) Filter.atTop (nhds lam)) :
    Filter.Tendsto
      (fun k ↦
        (∫ X, (N k : ℝ)⁻¹ *
            ∑ i : Fin (N k), ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2
          ∂TauCeti.Probability.stdGaussianMatrix (N k) (D k)) /
          ((D k : ℝ)⁻¹ *
            ∫ x in Set.Ioi (0 : ℝ),
              ProbabilityTheory.marchenkoPasturDensity ((N k : ℝ) / (D k : ℝ)) x / x))
      Filter.atTop (nhds 1) := by
  obtain ⟨hev_dim, hD_sub_N⟩ := eventually_dim_and_tendsto_sub hN hlam hND
  have hinv_diff : Filter.Tendsto (fun k ↦ ((D k : ℝ) - (N k : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hD_sub_N
  have hlim : Filter.Tendsto (fun k ↦ (1 - ((D k : ℝ) - (N k : ℝ))⁻¹)⁻¹)
      Filter.atTop (nhds (1 - 0)⁻¹) :=
    (tendsto_const_nhds.sub hinv_diff).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev_dim] with k ⟨hNk1, hNkd⟩
  rw [expected_mean_inv_sq_singularValues_div_marchenkoPastur hNk1 (by omega)]
  have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
  have hdn0 : (D k : ℝ) - (N k : ℝ) ≠ 0 := by linarith
  have hdn1 : (D k : ℝ) - (N k : ℝ) - 1 ≠ 0 := by linarith
  field_simp

end MarchenkoPasturComparison

/-! ### Joint `(X, ω)` moments, non-asymptotic bounds, and asymptotic theorem -/

section JointMomentsAndMainTheorem

private theorem measurable_toLp_fin (n : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  fun_prop

private theorem measurable_matrix_inv (n : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) := by
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) =
      fun M ↦ M.det⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hY2 : Integrable (fun x ↦ Y x ^ 2) μ) :
    (∫ x, Y x ∂μ) ^ 2 ≤ ∫ x, Y x ^ 2 ∂μ := by
  have hLp : MemLp Y 2 μ :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 (by simpa using hY2)
  have hvar := variance_eq_sub hLp
  simp only [Pi.pow_apply] at hvar
  linarith [variance_nonneg Y μ]

private theorem map_norm_sq_iidStdGaussian (n : ℕ) :
    (ProbabilityTheory.iidStdGaussian n).map (fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (n : ℝ) := by
  have hfun : (fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, ω i ^ 2 := by
    funext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]
  unfold ProbabilityTheory.iidStdGaussian
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) 1

private theorem integrable_norm_sq_iidStdGaussian (n : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2)
      (ProbabilityTheory.iidStdGaussian n) := by
  have hchi : Integrable id (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) := by
    rcases n with _ | m
    · simp only [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hm]
      have h1 : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ))
          (gammaMeasure (((m + 1 : ℕ) : ℝ) / 2) (1 / 2)) :=
        (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
          (a := ((m + 1 : ℕ) : ℝ) / 2) (r := 1 / 2) (half_pos hm)
          (by norm_num) 1).2 (by linarith)
      exact h1.congr (.of_forall fun x ↦ by simp)
  rw [← map_norm_sq_iidStdGaussian] at hchi
  exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).1 hchi

private theorem integral_norm_sq_iidStdGaussian (n : ℕ) :
    ∫ ω : Fin n → ℝ, ‖WithLp.toLp 2 ω‖ ^ 2 ∂ProbabilityTheory.iidStdGaussian n = (n : ℝ) := by
  have h := integral_map (μ := ProbabilityTheory.iidStdGaussian n) (f := id)
    (φ := fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) (by fun_prop) aestronglyMeasurable_id
  simp only [id_eq] at h
  rw [← h, map_norm_sq_iidStdGaussian,
    TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg n)]

private theorem integrable_norm_pow_four_iidStdGaussian (n : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 4)
      (ProbabilityTheory.iidStdGaussian n) := by
  have hchi : Integrable (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) := by
    rcases n with _ | m
    · simp only [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hm]
      have h2 : Integrable (fun x : ℝ ↦ x ^ (2 : ℝ))
          (gammaMeasure (((m + 1 : ℕ) : ℝ) / 2) (1 / 2)) :=
        (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
          (a := ((m + 1 : ℕ) : ℝ) / 2) (r := 1 / 2) (half_pos hm)
          (by norm_num) 2).2 (by linarith)
      exact h2.congr (.of_forall fun x ↦ by norm_cast)
  rw [← map_norm_sq_iidStdGaussian] at hchi
  have hcomp := (integrable_map_measure ((continuous_pow 2).measurable.aestronglyMeasurable)
    (by fun_prop)).1 hchi
  refine hcomp.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  ring

private theorem integral_norm_pow_four_iidStdGaussian (n : ℕ) :
    ∫ ω : Fin n → ℝ, ‖WithLp.toLp 2 ω‖ ^ 4 ∂ProbabilityTheory.iidStdGaussian n =
      (n : ℝ) * ((n : ℝ) + 2) := by
  have hpow : (fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 4) =
      fun ω ↦ (‖WithLp.toLp 2 ω‖ ^ 2) ^ 2 := by
    funext ω
    ring
  rw [hpow, ← integral_map (μ := ProbabilityTheory.iidStdGaussian n) (f := fun x : ℝ ↦ x ^ 2)
      (φ := fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) (by fun_prop)
      ((continuous_pow 2).measurable.aestronglyMeasurable),
    map_norm_sq_iidStdGaussian]
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) := by
    rw [← map_norm_sq_iidStdGaussian]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hchi_sq : Integrable (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) := by
    rw [← map_norm_sq_iidStdGaussian]
    have hcomp : Integrable ((fun x : ℝ ↦ x ^ 2) ∘
        fun ω : Fin n → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) (ProbabilityTheory.iidStdGaussian n) := by
      refine (integrable_norm_pow_four_iidStdGaussian n).congr (.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      ring
    exact (integrable_map_measure ((continuous_pow 2).measurable.aestronglyMeasurable)
      (by fun_prop)).2 hcomp
  have hLp : MemLp id 2 (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (by simpa using hchi_sq)
  have hvar := ProbabilityTheory.variance_eq_sub hLp
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg n),
    TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg n)] at hvar
  linarith

private noncomputable def approxPinv {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Xᵀ * (X * Xᵀ)⁻¹

private theorem measurable_approxPinv (n d : ℕ) :
    Measurable (approxPinv (n := n) (d := d)) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
  have hprod : Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ X * Xᵀ) := by
    fun_prop
  have h2 : Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ (X * Xᵀ)⁻¹) :=
    (measurable_matrix_inv n).comp hprod
  simp only [approxPinv, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun (k : Fin n) _ ↦ ?_
  have hXkj : Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ X k j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  have hinvki : Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ (X * Xᵀ)⁻¹ k i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp h2)
  exact hXkj.mul hinvki

private theorem measurable_approxErr (n d : ℕ) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ‖WithLp.toLp 2 (approxPinv p.1 *ᵥ p.2)‖) := by
  refine (measurable_toLp_fin d).norm.comp (Measurable.of_eval fun j ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦ ?_
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    ((measurable_approxPinv n d).comp measurable_fst))).mul
      ((measurable_pi_apply i).comp measurable_snd)

private theorem ae_posDef_prod_stdGaussianMatrix (n d : ℕ) (hnd : n ≤ d) :
    ∀ᵐ p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ)
      ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)),
      (p.1 * p.1ᵀ).PosDef := by
  have hae := ae_posDef_mul_transpose_stdGaussianMatrix hnd
  rw [ae_iff] at hae ⊢
  have hpre : {p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) | ¬ (p.1 * p.1ᵀ).PosDef} =
      {X : Matrix (Fin n) (Fin d) ℝ | ¬ (X * Xᵀ).PosDef} ×ˢ Set.univ := by
    ext p
    simp
  rw [hpre, Measure.prod_prod, hae, zero_mul]

private theorem ae_pinv_eq_approxPinv_prod {n d : ℕ} (hnd : n ≤ d) (k : ℕ) :
    (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖ ^ k) =ᵐ[
      (TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)]
      fun p ↦ ‖WithLp.toLp 2 (approxPinv p.1 *ᵥ p.2)‖ ^ k := by
  filter_upwards [ae_posDef_prod_stdGaussianMatrix n d hnd] with p hp
  have hpinv : p.1.pinv = approxPinv p.1 :=
    (minNormLeastSquares_of_posDef_mul_transpose hp 0).1
  simp only [hpinv]

private theorem integrable_and_integral_sq_prod {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 2 ≤ d) :
    Integrable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖ ^ 2)
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) ∧
    ∫ p, ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖ ^ 2
        ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) =
      (n : ℝ) / ((d : ℝ) - (n : ℝ) - 1) := by
  let g : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 (approxPinv p.1 *ᵥ p.2)‖ ^ 2
  have hg_meas : AEStronglyMeasurable g
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) :=
    ((continuous_pow 2).measurable.comp (measurable_approxErr n d)).aestronglyMeasurable
  have hg_inner : ∀ ω : Fin n → ℝ,
      Integrable (fun X ↦ g (X, ω)) (TauCeti.Probability.stdGaussianMatrix n d) ∧
      ∫ X, g (X, ω) ∂TauCeti.Probability.stdGaussianMatrix n d =
        ‖WithLp.toLp 2 ω‖ ^ 2 / ((d : ℝ) - (n : ℝ) - 1) := by
    intro ω
    have hae : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ g (X, ω)) =ᵐ[
        TauCeti.Probability.stdGaussianMatrix n d]
        fun X ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2 := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (by omega : n ≤ d)] with X hX
      have hpinv : X.pinv = approxPinv X :=
        (minNormLeastSquares_of_posDef_mul_transpose hX 0).1
      simp [g, hpinv]
    exact ⟨(integrable_norm_sq_pinv_mulVec_stdGaussianMatrix hn hnd ω).congr hae.symm,
      (integral_congr_ae hae).trans (integral_norm_sq_pinv_mulVec_stdGaussianMatrix hn hnd ω)⟩
  have hg_prod : Integrable g
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) := by
    rw [integrable_prod_iff' hg_meas]
    refine ⟨.of_forall fun ω ↦ (hg_inner ω).1, ?_⟩
    have hnorm : (fun ω : Fin n → ℝ ↦
        ∫ X, ‖g (X, ω)‖ ∂TauCeti.Probability.stdGaussianMatrix n d) =
        fun ω ↦ ((d : ℝ) - (n : ℝ) - 1)⁻¹ * ‖WithLp.toLp 2 ω‖ ^ 2 := by
      funext ω
      rw [show (fun X ↦ ‖g (X, ω)‖) = fun X ↦ g (X, ω) from
        funext fun X ↦ Real.norm_of_nonneg (by dsimp only [g]; positivity),
        (hg_inner ω).2, div_eq_inv_mul]
    rw [hnorm]
    exact (integrable_norm_sq_iidStdGaussian n).const_mul _
  have hae_eq := ae_pinv_eq_approxPinv_prod (n := n) (d := d) (by omega) 2
  refine ⟨hg_prod.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_prod_symm g hg_prod]
  simp_rw [(hg_inner _).2, div_eq_mul_inv]
  rw [integral_mul_const, integral_norm_sq_iidStdGaussian]

/-- **Joint second moment of pseudoinverse noise error.** For `1 ≤ n`, `n + 2 ≤ d`, any
signal `θ : Fin d → ℝ`, and independent
`(X, ω) ~ TauCeti.Probability.stdGaussianMatrix n d × ProbabilityTheory.iidStdGaussian n`,
`𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂² = n / (d - n - 1)`. -/
theorem expected_sq_pinv_observation_error {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 2 ≤ d)
    (θ : Fin d → ℝ) :
    ∫ p, ‖WithLp.toLp 2
        (minNormLeastSquares p.1 (linearObservation p.1 θ p.2) -
          minNormLeastSquares p.1 (p.1 *ᵥ θ))‖ ^ 2
      ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) =
      (n : ℝ) / ((d : ℝ) - (n : ℝ) - 1) := by
  simp_rw [norm_minNormLeastSquares_linearObservation_sub]
  exact (integrable_and_integral_sq_prod hn hnd).2

private theorem integrable_and_integral_pow_four_prod {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 4 ≤ d) :
    Integrable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖ ^ 4)
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) ∧
    ∫ p, ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖ ^ 4
        ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) =
      (n : ℝ) * ((n : ℝ) + 2) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3)) := by
  let g : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 (approxPinv p.1 *ᵥ p.2)‖ ^ 4
  have hg_meas : AEStronglyMeasurable g
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) :=
    ((continuous_pow 4).measurable.comp (measurable_approxErr n d)).aestronglyMeasurable
  have hg_inner : ∀ ω : Fin n → ℝ,
      Integrable (fun X ↦ g (X, ω)) (TauCeti.Probability.stdGaussianMatrix n d) ∧
      ∫ X, g (X, ω) ∂TauCeti.Probability.stdGaussianMatrix n d =
        ‖WithLp.toLp 2 ω‖ ^ 4 / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3)) := by
    intro ω
    have hae : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ g (X, ω)) =ᵐ[
        TauCeti.Probability.stdGaussianMatrix n d]
        fun X ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 4 := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (by omega : n ≤ d)] with X hX
      have hpinv : X.pinv = approxPinv X :=
        (minNormLeastSquares_of_posDef_mul_transpose hX 0).1
      simp [g, hpinv]
    exact ⟨(integrable_norm_pow_four_pinv_mulVec_stdGaussianMatrix hn hnd ω).congr hae.symm,
      (integral_congr_ae hae).trans
        (integral_norm_pow_four_pinv_mulVec_stdGaussianMatrix hn hnd ω)⟩
  have hg_prod : Integrable g
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) := by
    rw [integrable_prod_iff' hg_meas]
    refine ⟨.of_forall fun ω ↦ (hg_inner ω).1, ?_⟩
    have hnorm : (fun ω : Fin n → ℝ ↦
        ∫ X, ‖g (X, ω)‖ ∂TauCeti.Probability.stdGaussianMatrix n d) =
        fun ω ↦ (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3))⁻¹ *
          ‖WithLp.toLp 2 ω‖ ^ 4 := by
      funext ω
      rw [show (fun X ↦ ‖g (X, ω)‖) = fun X ↦ g (X, ω) from
        funext fun X ↦ Real.norm_of_nonneg (by dsimp only [g]; positivity),
        (hg_inner ω).2, div_eq_inv_mul]
    rw [hnorm]
    exact (integrable_norm_pow_four_iidStdGaussian n).const_mul _
  have hae_eq := ae_pinv_eq_approxPinv_prod (n := n) (d := d) (by omega) 4
  refine ⟨hg_prod.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_prod_symm g hg_prod]
  simp_rw [(hg_inner _).2, div_eq_mul_inv]
  rw [integral_mul_const, integral_norm_pow_four_iidStdGaussian]

/-- **Joint fourth moment of pseudoinverse noise error.** For `1 ≤ n`, `n + 4 ≤ d`, any
signal `θ : Fin d → ℝ`, and independent
`(X, ω) ~ TauCeti.Probability.stdGaussianMatrix n d × ProbabilityTheory.iidStdGaussian n`,
`𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂⁴ = n (n + 2) / ((d - n - 1)(d - n - 3))`. -/
theorem expected_pow_four_pinv_observation_error {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 4 ≤ d)
    (θ : Fin d → ℝ) :
    ∫ p, ‖WithLp.toLp 2
        (minNormLeastSquares p.1 (linearObservation p.1 θ p.2) -
          minNormLeastSquares p.1 (p.1 *ᵥ θ))‖ ^ 4
      ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) =
      (n : ℝ) * ((n : ℝ) + 2) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3)) := by
  simp_rw [norm_minNormLeastSquares_linearObservation_sub]
  exact (integrable_and_integral_pow_four_prod hn hnd).2

private theorem integrable_pinv_prod {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 2 ≤ d) :
    Integrable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖)
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) := by
  have hae_eq : (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖) =ᵐ[
        (TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)]
      fun p ↦ ‖WithLp.toLp 2 (approxPinv p.1 *ᵥ p.2)‖ := by
    simpa only [pow_one] using ae_pinv_eq_approxPinv_prod (n := n) (d := d) (by omega) 1
  have hmeas : AEStronglyMeasurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖)
      ((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) :=
    (measurable_approxErr n d).aestronglyMeasurable.congr hae_eq.symm
  exact ((memLp_two_iff_integrable_sq hmeas).mpr
    (integrable_and_integral_sq_prod hn hnd).1).integrable one_le_two

/-- **Two-sided non-asymptotic bounds on expected pseudoinverse noise norm.** For `1 ≤ n`,
`n + 4 ≤ d`, and any signal `θ : Fin d → ℝ`, the expected error
`𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂` satisfies
`√(n / (d - n - 1)) - √(2 (d - 1) / ((d - n - 1)(d - n - 3))) ≤`
`𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂ ≤ √(n / (d - n - 1))`. -/
theorem expected_pinv_observation_error_bounds {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 4 ≤ d)
    (θ : Fin d → ℝ) :
    Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) -
        Real.sqrt (2 * ((d : ℝ) - 1) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3))) ≤
      ∫ p, ‖WithLp.toLp 2
          (minNormLeastSquares p.1 (linearObservation p.1 θ p.2) -
            minNormLeastSquares p.1 (p.1 *ᵥ θ))‖
        ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) ∧
    ∫ p, ‖WithLp.toLp 2
        (minNormLeastSquares p.1 (linearObservation p.1 θ p.2) -
          minNormLeastSquares p.1 (p.1 *ᵥ θ))‖
      ∂((TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)) ≤
      Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) := by
  let μ := (TauCeti.Probability.stdGaussianMatrix n d).prod (ProbabilityTheory.iidStdGaussian n)
  let Z : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 (p.1.pinv *ᵥ p.2)‖
  have hint1 : Integrable Z μ := integrable_pinv_prod hn (by omega)
  have hint2 : Integrable (fun p ↦ Z p ^ 2) μ := (integrable_and_integral_sq_prod hn (by omega)).1
  have hint4 : Integrable (fun p ↦ Z p ^ 4) μ := (integrable_and_integral_pow_four_prod hn hnd).1
  have hm2 : ∫ p, Z p ^ 2 ∂μ = (n : ℝ) / ((d : ℝ) - (n : ℝ) - 1) :=
    (integrable_and_integral_sq_prod hn (by omega)).2
  have hm4 : ∫ p, Z p ^ 4 ∂μ =
      (n : ℝ) * ((n : ℝ) + 2) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3)) :=
    (integrable_and_integral_pow_four_prod hn hnd).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : (n : ℝ) + 4 ≤ (d : ℝ) := by exact_mod_cast hnd
  have hdn1_pos : 0 < (d : ℝ) - (n : ℝ) - 1 := by linarith
  have hdn3_pos : 0 < (d : ℝ) - (n : ℝ) - 3 := by linarith
  let c : ℝ := Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hn_pos hdn1_pos)
  have hc_sq : c ^ 2 = (n : ℝ) / ((d : ℝ) - (n : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hn_pos.le hdn1_pos.le)
  have hupper_sq : (∫ p, Z p ∂μ) ^ 2 ≤ ∫ p, Z p ^ 2 ∂μ :=
    sq_integral_le_integral_sq hint1 hint2
  have hupper : ∫ p, Z p ∂μ ≤ c :=
    Real.le_sqrt_of_sq_le (hm2 ▸ hupper_sq)
  have hint_diff2 : Integrable (fun p ↦ Z p ^ 2 - c ^ 2) μ := hint2.sub (integrable_const _)
  have hint_abs_diff2 : Integrable (fun p ↦ |Z p ^ 2 - c ^ 2|) μ := hint_diff2.norm
  have hint_sq_diff2 : Integrable (fun p ↦ (Z p ^ 2 - c ^ 2) ^ 2) μ := by
    have hexp : (fun p ↦ (Z p ^ 2 - c ^ 2) ^ 2) =
        fun p ↦ Z p ^ 4 - (2 * c ^ 2) * Z p ^ 2 + c ^ 4 := by
      funext p
      ring
    rw [hexp]
    exact (hint4.sub (hint2.const_mul _)).add (integrable_const _)
  have hpt_lower : ∀ p, c - Z p ≤ |Z p ^ 2 - c ^ 2| / c := by
    intro p
    have hZ_nonneg : 0 ≤ Z p := norm_nonneg _
    have hsum_ge : c ≤ Z p + c := by linarith
    have hmul : (c - Z p) * c ≤ |Z p - c| * (Z p + c) := by
      calc (c - Z p) * c
          ≤ |c - Z p| * c := mul_le_mul_of_nonneg_right (le_abs_self _) hc_pos.le
        _ = |Z p - c| * c := by rw [abs_sub_comm]
        _ ≤ |Z p - c| * (Z p + c) := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    have habs_prod : |Z p - c| * (Z p + c) = |Z p ^ 2 - c ^ 2| := by
      have hpos : 0 ≤ Z p + c := by linarith
      calc |Z p - c| * (Z p + c)
          = |Z p - c| * |Z p + c| := by rw [abs_of_nonneg hpos]
        _ = |(Z p - c) * (Z p + c)| := (abs_mul _ _).symm
        _ = |Z p ^ 2 - c ^ 2| := by ring_nf
    rw [le_div_iff₀ hc_pos]
    linarith
  have hint_lower : c - ∫ p, Z p ∂μ ≤ (∫ p, |Z p ^ 2 - c ^ 2| ∂μ) / c := by
    have h1 : ∫ p, (c - Z p) ∂μ ≤ ∫ p, |Z p ^ 2 - c ^ 2| / c ∂μ :=
      integral_mono ((integrable_const c).sub hint1) (hint_abs_diff2.div_const c) hpt_lower
    rw [integral_sub (integrable_const c) hint1, integral_const, probReal_univ, one_smul,
      integral_div] at h1
    exact h1
  have hjensen_diff2 : (∫ p, |Z p ^ 2 - c ^ 2| ∂μ) ^ 2 ≤ ∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ := by
    have h := sq_integral_le_integral_sq hint_abs_diff2
      (hint_sq_diff2.congr (.of_forall fun p ↦ (sq_abs _).symm))
    simpa only [sq_abs] using h
  have hvar_m2 : ∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ =
      2 * (n : ℝ) * ((d : ℝ) - 1) / (((d : ℝ) - (n : ℝ) - 1) ^ 2 * ((d : ℝ) - (n : ℝ) - 3)) := by
    have hcongr : ∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ =
        ∫ p, (Z p ^ 4 - (2 * c ^ 2) * Z p ^ 2 + c ^ 4) ∂μ :=
      integral_congr_ae (.of_forall fun p ↦ by ring)
    rw [hcongr,
      integral_add (f := fun p ↦ Z p ^ 4 - (2 * c ^ 2) * Z p ^ 2) (g := fun _ ↦ c ^ 4)
        (hint4.sub (hint2.const_mul (2 * c ^ 2))) (integrable_const (c ^ 4)),
      integral_sub (f := fun p ↦ Z p ^ 4) (g := fun p ↦ (2 * c ^ 2) * Z p ^ 2)
        hint4 (hint2.const_mul (2 * c ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm4, hm2,
      show c ^ 4 = (c ^ 2) ^ 2 by ring, hc_sq]
    have hdn1_ne : (d : ℝ) - (n : ℝ) - 1 ≠ 0 := hdn1_pos.ne'
    have hdn3_ne : (d : ℝ) - (n : ℝ) - 3 ≠ 0 := hdn3_pos.ne'
    field_simp
    ring
  have hrel : Real.sqrt (∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ) / c =
      Real.sqrt (2 * ((d : ℝ) - 1) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3))) := by
    rw [hvar_m2]
    have hident : 2 * (n : ℝ) * ((d : ℝ) - 1) /
        (((d : ℝ) - (n : ℝ) - 1) ^ 2 * ((d : ℝ) - (n : ℝ) - 3)) =
        c ^ 2 * (2 * ((d : ℝ) - 1) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3))) := by
      rw [hc_sq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hdn1_ne : (d : ℝ) - (n : ℝ) - 1 ≠ 0 := hdn1_pos.ne'
      have hdn3_ne : (d : ℝ) - (n : ℝ) - 3 ≠ 0 := hdn3_pos.ne'
      field_simp
    rw [hident, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
    exact mul_div_cancel_left₀ _ hc_pos.ne'
  have hsqrt_le : ∫ p, |Z p ^ 2 - c ^ 2| ∂μ ≤ Real.sqrt (∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ) :=
    Real.le_sqrt_of_sq_le hjensen_diff2
  have hlower : c - Real.sqrt
      (2 * ((d : ℝ) - 1) / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3))) ≤
      ∫ p, Z p ∂μ := by
    have hdiv : (∫ p, |Z p ^ 2 - c ^ 2| ∂μ) / c ≤
        Real.sqrt (∫ p, (Z p ^ 2 - c ^ 2) ^ 2 ∂μ) / c :=
      div_le_div_of_nonneg_right hsqrt_le hc_pos.le
    linarith
  simp_rw [norm_minNormLeastSquares_linearObservation_sub]
  exact ⟨hlower, hupper⟩

/-- **Main Theorem (asymptotic scaling of expected pseudoinverse noise error).** For any
sequences `N, D : ℕ → ℕ` with `N k → ∞` and `N k / D k → λ ∈ (0, 1)`, and any sequence of true
signals `θ k : Fin (D k) → ℝ`, the expected `ℓ²`-norm error of the minimum-norm least-squares
estimator satisfies
`𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂ / √(N / (D - N)) → 1`. -/
theorem tendsto_expected_pinv_observation_error_div_sqrt
    {N D : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hND : Filter.Tendsto (fun k ↦ (N k : ℝ) / (D k : ℝ)) Filter.atTop (nhds lam))
    (θ : ∀ k, Fin (D k) → ℝ) :
    Filter.Tendsto
      (fun k ↦
        (∫ p, ‖WithLp.toLp 2
            (minNormLeastSquares p.1 (linearObservation p.1 (θ k) p.2) -
              minNormLeastSquares p.1 (p.1 *ᵥ θ k))‖
          ∂((TauCeti.Probability.stdGaussianMatrix (N k) (D k)).prod
            (ProbabilityTheory.iidStdGaussian (N k)))) /
          Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 1) := by
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  obtain ⟨hev_dim, hD_sub_N⟩ := eventually_dim_and_tendsto_sub hN hlam hND
  have hratio_arg : Filter.Tendsto (fun k ↦ (N k : ℝ) / ((D k : ℝ) - (N k : ℝ)))
      Filter.atTop (nhds (lam / (1 - lam))) := by
    have hquot := hND.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hND) (by linarith : 1 - lam ≠ 0)
    refine hquot.congr' ?_
    filter_upwards [hev_dim] with k ⟨_, hNkd⟩
    dsimp only [Pi.div_apply]
    have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
    have hDk_ne : (D k : ℝ) ≠ 0 := by
      have hNk_nonneg : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
      linarith
    have hdn_ne : (D k : ℝ) - (N k : ℝ) ≠ 0 := by linarith
    field_simp
  have hratio_lim : Filter.Tendsto
      (fun k ↦ Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds (Real.sqrt (lam / (1 - lam)))) :=
    (Real.continuous_sqrt.tendsto _).comp hratio_arg
  have hscale_arg : Filter.Tendsto
      (fun k ↦ ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ) - 1)) /
        ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 1) := by
    have hinv_diff : Filter.Tendsto (fun k ↦ ((D k : ℝ) - (N k : ℝ) - 1)⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (hD_sub_N.atTop_add tendsto_const_nhds)
    have h1 : Filter.Tendsto (fun k ↦ 1 + ((D k : ℝ) - (N k : ℝ) - 1)⁻¹)
        Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv_diff
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev_dim] with k ⟨hNk1, hNkd⟩
    have hNk_ne : (N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
    have hdn0 : (D k : ℝ) - (N k : ℝ) ≠ 0 := by linarith
    have hdn1 : (D k : ℝ) - (N k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hscale_sqrt : Filter.Tendsto
      (fun k ↦ Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ) - 1)) /
        Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 1) := by
    have hcont : Filter.Tendsto
        (fun k ↦ Real.sqrt (((N k : ℝ) / ((D k : ℝ) - (N k : ℝ) - 1)) /
          ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ)))))
        Filter.atTop (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hscale_arg
    rw [Real.sqrt_one] at hcont
    refine hcont.congr' ?_
    filter_upwards [hev_dim] with k ⟨_, hNkd⟩
    have hNk_nonneg : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
    have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
    have hdn1_nonneg : 0 ≤ (D k : ℝ) - (N k : ℝ) - 1 := by linarith
    exact Real.sqrt_div (div_nonneg hNk_nonneg hdn1_nonneg) _
  have herr_arg : Filter.Tendsto
      (fun k ↦ 2 * ((D k : ℝ) - 1) / (((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ 2 * (1 + (N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
        Filter.atTop (nhds (2 * (1 + lam / (1 - lam)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hratio_arg)
    have h2 : Filter.Tendsto (fun k ↦ ((D k : ℝ) - (N k : ℝ) - 3)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (hD_sub_N.atTop_add tendsto_const_nhds)
    have hupper_err : Filter.Tendsto
        (fun k ↦ 2 * (D k : ℝ) / (((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3)))
        Filter.atTop (nhds 0) := by
      have hmul := (h1.mul hscale_arg).mul h2
      rw [mul_one, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [hev_dim] with k ⟨hNk1, hNkd⟩
      have hNk_ne : (N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
      have hdn0 : (D k : ℝ) - (N k : ℝ) ≠ 0 := by linarith
      have hdn1 : (D k : ℝ) - (N k : ℝ) - 1 ≠ 0 := by linarith
      have hdn3 : (D k : ℝ) - (N k : ℝ) - 3 ≠ 0 := by linarith
      field_simp
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_err ?_ ?_
    · filter_upwards [hev_dim] with k ⟨_, hNkd⟩
      have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
      have hd1 : 0 ≤ (D k : ℝ) - 1 := by
        have hNk_nonneg : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
        linarith
      have hdn1 : 0 ≤ (D k : ℝ) - (N k : ℝ) - 1 := by linarith
      have hdn3 : 0 ≤ (D k : ℝ) - (N k : ℝ) - 3 := by linarith
      positivity
    · filter_upwards [hev_dim] with k ⟨_, hNkd⟩
      have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
      have hden : 0 ≤ ((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3) := by
        have hdn1 : 0 ≤ (D k : ℝ) - (N k : ℝ) - 1 := by linarith
        have hdn3 : 0 ≤ (D k : ℝ) - (N k : ℝ) - 3 := by linarith
        positivity
      exact div_le_div_of_nonneg_right (by linarith) hden
  have herr_sqrt : Filter.Tendsto
      (fun k ↦ Real.sqrt
        (2 * ((D k : ℝ) - 1) / (((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3))))
      Filter.atTop (nhds 0) := by
    have hcont := (Real.continuous_sqrt.tendsto 0).comp herr_arg
    rw [Real.sqrt_zero] at hcont
    exact hcont
  have hlim_pos : 0 < Real.sqrt (lam / (1 - lam)) :=
    Real.sqrt_pos.mpr (div_pos hlam0 (by linarith))
  have herr_div : Filter.Tendsto
      (fun k ↦ Real.sqrt
        (2 * ((D k : ℝ) - 1) / (((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3))) /
        Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 0) := by
    have hdiv := herr_sqrt.div hratio_lim hlim_pos.ne'
    rw [zero_div] at hdiv
    exact hdiv
  have hlow_lim : Filter.Tendsto
      (fun k ↦ Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ) - 1)) /
          Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))) -
        Real.sqrt
          (2 * ((D k : ℝ) - 1) / (((D k : ℝ) - (N k : ℝ) - 1) * ((D k : ℝ) - (N k : ℝ) - 3))) /
          Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using hscale_sqrt.sub herr_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hscale_sqrt ?_ ?_
  · filter_upwards [hev_dim] with k ⟨hNk1, hNkd⟩
    have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
    have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (by omega)
    have hdn_pos : 0 < (D k : ℝ) - (N k : ℝ) := by linarith
    have hden_pos : 0 < Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))) :=
      Real.sqrt_pos.mpr (div_pos hNk_pos hdn_pos)
    have hb := (expected_pinv_observation_error_bounds hNk1 hNkd (θ k)).1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hb hden_pos.le
  · filter_upwards [hev_dim] with k ⟨hNk1, hNkd⟩
    have hcast_k : (N k : ℝ) + 4 ≤ (D k : ℝ) := by exact_mod_cast hNkd
    have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (by omega)
    have hdn_pos : 0 < (D k : ℝ) - (N k : ℝ) := by linarith
    have hden_pos : 0 < Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))) :=
      Real.sqrt_pos.mpr (div_pos hNk_pos hdn_pos)
    have hb := (expected_pinv_observation_error_bounds hNk1 hNkd (θ k)).2
    exact div_le_div_of_nonneg_right hb hden_pos.le

/-- **Main Theorem (fixed aspect ratio specialization).** When `N k / D k = λ ∈ (0, 1)` is
constant and `N k → ∞`, the expected `ℓ²`-norm error of the minimum-norm least-squares estimator
satisfies `𝔼_{X,ω} ‖X^\dagger y - X^\dagger X θ‖₂ / √(N / (D - N)) → 1`. -/
theorem tendsto_expected_pinv_observation_error_fixed_ratio
    {N D : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hND : ∀ k, (N k : ℝ) / (D k : ℝ) = lam)
    (θ : ∀ k, Fin (D k) → ℝ) :
    Filter.Tendsto
      (fun k ↦
        (∫ p, ‖WithLp.toLp 2
            (minNormLeastSquares p.1 (linearObservation p.1 (θ k) p.2) -
              minNormLeastSquares p.1 (p.1 *ᵥ θ k))‖
          ∂((TauCeti.Probability.stdGaussianMatrix (N k) (D k)).prod
            (ProbabilityTheory.iidStdGaussian (N k)))) /
          Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
      Filter.atTop (nhds 1) :=
  tendsto_expected_pinv_observation_error_div_sqrt hN hlam
    (tendsto_const_nhds.congr fun k ↦ (hND k).symm) θ

/-- Non-degenerate concrete witness for the main asymptotic scaling theorem with dimensions
`N k = k + 1`, `D k = 2 * (k + 1)`, aspect ratio `lam = 1 / 2 ∈ (0, 1)`, and `1`-sparse ternary
signal `θ k = (1, 0, …, 0)`. -/
theorem tendsto_expected_pinv_observation_error_witness :
    let N : ℕ → ℕ := fun k ↦ k + 1
    let D : ℕ → ℕ := fun k ↦ 2 * (k + 1)
    let lam : ℝ := 1 / 2
    let θ : ∀ k, Fin (D k) → ℝ := fun _ j ↦ if j.1 = 0 then 1 else 0
    Filter.Tendsto N Filter.atTop Filter.atTop ∧
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, (N k : ℝ) / (D k : ℝ) = lam) ∧
      (∀ k, IsTernarySignal (θ k) ∧ θ k ≠ 0) ∧
      Filter.Tendsto
        (fun k ↦
          (∫ p, ‖WithLp.toLp 2
              (minNormLeastSquares p.1 (linearObservation p.1 (θ k) p.2) -
                minNormLeastSquares p.1 (p.1 *ᵥ θ k))‖
            ∂((TauCeti.Probability.stdGaussianMatrix (N k) (D k)).prod
              (ProbabilityTheory.iidStdGaussian (N k)))) /
            Real.sqrt ((N k : ℝ) / ((D k : ℝ) - (N k : ℝ))))
        Filter.atTop (nhds 1) := by
  intro N D lam θ
  have hN : Filter.Tendsto N Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ by dsimp only [N]; omega⟩
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hND : ∀ k, (N k : ℝ) / (D k : ℝ) = lam := by
    intro k
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [N, D, lam]
    push_cast
    field_simp
  have hθ : ∀ k, IsTernarySignal (θ k) ∧ θ k ≠ 0 := by
    intro k
    refine ⟨isTernarySignal_iff.mpr fun j ↦ ?_, fun h0 ↦ ?_⟩
    · dsimp only [θ]
      split_ifs <;> simp
    · have h := congrFun h0 ⟨0, by simp [D]⟩
      simp [θ] at h
  exact ⟨hN, hlam, hND, hθ, tendsto_expected_pinv_observation_error_fixed_ratio hN hlam hND θ⟩

end JointMomentsAndMainTheorem

end Papers.arxiv_2103_10949
