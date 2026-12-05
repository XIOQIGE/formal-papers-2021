module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Coefficients of the inverse of functions for the subclass of the class U(\lambda)",
   arXiv:2104.11588 (arXiv:2104.11588v1, 2021-04-22), https://arxiv.org/abs/2104.11588.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schur–Carlson Inequality, Inverse Taylor Coefficients, and Series Composition

Establishes (under standard Lean axioms) the foundational coefficient identities and Schwarz-map
bounds used in the inverse coefficient analysis of the subclass of $\mathcal{U}(\lambda)$
(`main.tex`, `arXiv:2104.11588`, `arXiv:2104.11588v1`,
`2021-04-22`):
(1) the Schur–Carlson second-coefficient inequality $|c_2| \le 1 - |c_1|^2$ for Schwarz maps and
for bounded analytic maps on the unit disc;
(2) the `dslope` Taylor-coefficient shift and the first four Taylor coefficients of a local
holomorphic inverse (`A_2, A_3, A_4`), together with the convergent power series of
`Function.invFunOn f (Metric.ball 0 1)` on `Metric.ball (0 : ℂ) (1 / 4)` via Koebe's quarter
theorem;
(3) the geometric-product power series expansion of `((1 - w) * (1 - c * w))⁻¹`, the positive-index
subordination series identity, and the resulting composition identities for `taylorCoeffZero f 2`,
`3`, and `4`.

## Main declarations

- `Papers.arxiv_2104_11588.norm_taylorCoeffZero_two_le_of_isSchwarzMap`,
  `Papers.arxiv_2104_11588.norm_deriv_zero_le_one_sub_norm_sq_of_norm_le_one`: Schur–Carlson
  second-coefficient bound for `IsSchwarzMap` and bounded holomorphic functions on
  `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2104_11588.taylorCoeffZero_succ_eq_dslope`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_localInv_zero`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_localInv_one`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_localInv_two`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_localInv_three`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_localInv_four`,
  `Papers.arxiv_2104_11588.hasSum_invFunOn_ball_one_fourth_of_isSchlicht`: `dslope` coefficient
  shift, local inverse Taylor coefficients up to order `4`, and inverse series on
  `Metric.ball (0 : ℂ) (1 / 4)`.
- `Papers.arxiv_2104_11588.hasSum_inv_one_sub_mul_one_sub_mul`,
  `Papers.arxiv_2104_11588.sum_range_succ_geom_eq`,
  `Papers.arxiv_2104_11588.hasSum_dslope_of_eq_inv_one_sub_mul`,
  `Papers.arxiv_2104_11588.hasSum_dslope_sub_one_of_eq_inv_one_sub_mul`,
  `Papers.arxiv_2104_11588.tsum_taylorCoeffZero_succ_two_eq_div_of_lt_one`,
  `Papers.arxiv_2104_11588.taylorCoeffZero_eq_of_dslope_eq_inv_one_sub_mul`: rational product
  series expansion, positive-index subordination series identity, and Taylor coefficient
  composition identities for `dslope f 0 = ((1 - ω) * (1 - λ * ω))⁻¹`.

## Source correspondence

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`):

- Lines 95 & 111 (Schur–Carlson inequality): `norm_taylorCoeffZero_two_le_of_isSchwarzMap`,
  `norm_deriv_zero_le_one_sub_norm_sq_of_norm_le_one`.
- ``, ``, `` (inverse expansion on `|w| < 1/4` and
  coefficients): `taylorCoeffZero_succ_eq_dslope`, `taylorCoeffZero_localInv_zero`,
  `taylorCoeffZero_localInv_one`, `taylorCoeffZero_localInv_two`,
  `taylorCoeffZero_localInv_three`, `taylorCoeffZero_localInv_four`,
  `hasSum_invFunOn_ball_one_fourth_of_isSchlicht`.
- ``, `` (subordination series and coefficient composition):
  `hasSum_inv_one_sub_mul_one_sub_mul`, `sum_range_succ_geom_eq`,
  `hasSum_dslope_of_eq_inv_one_sub_mul`, `hasSum_dslope_sub_one_of_eq_inv_one_sub_mul`,
  `tsum_taylorCoeffZero_succ_two_eq_div_of_lt_one`,
  `taylorCoeffZero_eq_of_dslope_eq_inv_one_sub_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11588

open Complex Filter Metric Set Topology

/-! ### Difference-quotient Taylor shift and Schur–Carlson inequality -/

section SchurCarlson

private lemma taylorCoeffZero_succ_eq_dslope_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (k : ℕ) :
    taylorCoeffZero f (k + 1) = taylorCoeffZero (dslope f 0) k := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  let a : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => taylorCoeffZero (dslope f 0) m
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    intro z hz
    have hmul : HasSum (fun m : ℕ ↦ taylorCoeffZero (dslope f 0) m * z ^ (m + 1)) (f z) := by
      have hfz : z * dslope f 0 z = f z := by
        have h := sub_smul_dslope f 0 z
        rwa [sub_zero, smul_eq_mul, hf0, sub_zero] at h
      rw [← hfz]
      exact ((hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun m ↦ by
        rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a n * z ^ n) 1).mp (by
      simpa [a] using hmul)
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)

/-- For a normalized analytic function `f`, the `(k + 1)`-th Taylor coefficient at `0` equals
the `k`-th Taylor coefficient of the difference quotient `dslope f 0`. -/
theorem taylorCoeffZero_succ_eq_dslope {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (k : ℕ) :
    taylorCoeffZero f (k + 1) = taylorCoeffZero (dslope f 0) k :=
  taylorCoeffZero_succ_eq_dslope_of_differentiableOn hf.differentiableOn hf.map_zero k

/-- **Schur–Carlson second-coefficient inequality for Schwarz maps:** for every `ω ∈ IsSchwarzMap`,
`‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2`. -/
theorem norm_taylorCoeffZero_two_le_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have h1 : taylorCoeffZero ω 1 = ψ 0 := by
    rw [taylorCoeffZero_one]
    exact (dslope_same ω 0).symm
  have h2 : taylorCoeffZero ω 2 = deriv ψ 0 := by
    rw [taylorCoeffZero_succ_eq_dslope_of_differentiableOn hω.differentiableOn hω.map_zero 1,
      taylorCoeffZero_one]
  rw [h1, h2]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun z hz ↦ by
      simp only [Function.comp_apply, hnorm]
      exact hω.norm_dslope_le_one hz
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ z₀)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz₀ hismax
    have hd0 : deriv ψ 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
      exact deriv_const 0 (ψ z₀)
    have hψ0_le : ‖ψ 0‖ ≤ 1 := hω.norm_dslope_le_one (mem_ball_self one_pos)
    rw [hd0, norm_zero]
    nlinarith [norm_nonneg (ψ 0)]
  · push Not at hmax
    have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hz) (hmax z hz))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hmaps (mem_ball_self one_pos)
    have hψ0_lt : ‖ψ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have hpos : 0 < 1 - ‖ψ 0‖ ^ 2 := by nlinarith [norm_nonneg (ψ 0)]
    simpa [div_le_one hpos] using hsp

/-- **Schur–Carlson derivative bound for unit-disc bounded holomorphic maps:** if `φ` is complex
differentiable on `Metric.ball (0 : ℂ) 1` with `‖φ z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`,
then `‖φ 0‖ ≤ 1` and `‖deriv φ 0‖ ≤ 1 - ‖φ 0‖ ^ 2`. -/
theorem norm_deriv_zero_le_one_sub_norm_sq_of_norm_le_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) :
    ‖φ 0‖ ≤ 1 ∧ ‖deriv φ 0‖ ≤ 1 - ‖φ 0‖ ^ 2 := by
  let ω : ℂ → ℂ := fun z ↦ z * φ z
  have hω : IsSchwarzMap ω := by
    rw [isSchwarzMap_iff]
    refine ⟨differentiableOn_id.mul hφ, fun z hz ↦ ?_, zero_mul _⟩
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖z‖ * ‖φ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (hle z hz) (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ < 1 := mem_ball_zero_iff.mp hz
  have hdω : dslope ω 0 = φ := by
    ext z
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same]
      have hφ0 : HasDerivAt φ (deriv φ 0) 0 :=
        (hφ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      simpa [ω] using ((hasDerivAt_id' (0 : ℂ)).fun_mul hφ0).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp [ω, hz0]
  have h1 : taylorCoeffZero ω 1 = φ 0 := by rw [taylorCoeffZero_one, ← dslope_same ω 0, hdω]
  have h2 : taylorCoeffZero ω 2 = deriv φ 0 := by
    rw [taylorCoeffZero_succ_eq_dslope_of_differentiableOn hω.differentiableOn hω.map_zero 1,
      hdω, taylorCoeffZero_one]
  have hbound := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  rw [h1, h2] at hbound
  exact ⟨hle 0 (mem_ball_self one_pos), hbound⟩

end SchurCarlson

/-! ### Taylor coefficient composition and fourth-order inverse coefficients -/

section CompositionAndInverse

private lemma coeff_taylorSeries_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n : ℕ) : PowerSeries.coeff n (TauCeti.taylorSeries f 0) = taylorCoeffZero f n := by
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    taylorCoeffZero_def]

private lemma taylorCoeffZero_comp_le_four {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) :
    taylorCoeffZero (F ∘ G) 1 = taylorCoeffZero F 1 * taylorCoeffZero G 1 ∧
      taylorCoeffZero (F ∘ G) 2 =
        taylorCoeffZero F 1 * taylorCoeffZero G 2 +
          taylorCoeffZero F 2 * (taylorCoeffZero G 1) ^ 2 ∧
      taylorCoeffZero (F ∘ G) 3 =
        taylorCoeffZero F 1 * taylorCoeffZero G 3 +
          2 * taylorCoeffZero F 2 * taylorCoeffZero G 1 * taylorCoeffZero G 2 +
          taylorCoeffZero F 3 * (taylorCoeffZero G 1) ^ 3 ∧
      taylorCoeffZero (F ∘ G) 4 =
        taylorCoeffZero F 1 * taylorCoeffZero G 4 +
          taylorCoeffZero F 2 * (2 * taylorCoeffZero G 1 * taylorCoeffZero G 3 +
            (taylorCoeffZero G 2) ^ 2) +
          3 * taylorCoeffZero F 3 * (taylorCoeffZero G 1) ^ 2 * taylorCoeffZero G 2 +
          taylorCoeffZero F 4 * (taylorCoeffZero G 1) ^ 4 := by
  let b := taylorCoeffZero F
  let c := taylorCoeffZero G
  let R : ℂ → ℂ := (Function.swap dslope 0)^[5] F
  have hR : AnalyticAt ℂ R 0 := hF.iterate_dslope 5
  have hRG : AnalyticAt ℂ (R ∘ G) 0 := hR.comp_of_eq hG hG0
  have hFG : AnalyticAt ℂ (F ∘ G) 0 := hF.comp_of_eq hG hG0
  have hdslope : ∀ j : ℕ, (Function.swap dslope 0)^[j] F 0 = b j := fun j ↦ by
    have h := hF.hasFPowerSeriesAt.iterate_dslope_apply_eq_coeff j
    simpa [b, taylorCoeffZero_def] using h
  have hdecomp : F ∘ G =
      (fun _ ↦ b 0) + (fun _ ↦ b 1) * G + (fun _ ↦ b 2) * G ^ 2 +
        (fun _ ↦ b 3) * G ^ 3 + (fun _ ↦ b 4) * G ^ 4 + G ^ 5 * (R ∘ G) := by
    ext z
    have hsum := TauCeti.sum_add_pow_sub_smul_iterate_dslope F 0 (G z) 5
    simp only [sub_zero, smul_eq_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hdslope] at hsum
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination -hsum
  let T : PowerSeries ℂ := TauCeti.taylorSeries G 0
  let S : PowerSeries ℂ := TauCeti.taylorSeries (R ∘ G) 0
  have hT_coeff : ∀ k : ℕ, PowerSeries.coeff k T = c k :=
    coeff_taylorSeries_eq_taylorCoeffZero hG
  have hT0 : PowerSeries.coeff 0 T = 0 := by rw [hT_coeff 0]; simp [c, hG0]
  have hX_dvd : PowerSeries.X ∣ T := by
    rw [← pow_one PowerSeries.X]
    exact PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by rw [Nat.lt_one_iff.mp hm, hT0]
  have hrem_zero : ∀ k < 5, PowerSeries.coeff k (T ^ 5 * S) = 0 := fun k hk ↦
    PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hX_dvd 5).mul_right S) k hk
  have hts_eq : TauCeti.taylorSeries (F ∘ G) 0 =
      PowerSeries.C (b 0) + PowerSeries.C (b 1) * T + PowerSeries.C (b 2) * T ^ 2 +
        PowerSeries.C (b 3) * T ^ 3 + PowerSeries.C (b 4) * T ^ 4 + T ^ 5 * S := by
    have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ b 0) 0 := analyticAt_const
    have h2 : AnalyticAt ℂ ((fun _ : ℂ ↦ b 1) * G) 0 := analyticAt_const.mul hG
    have h3 : AnalyticAt ℂ ((fun _ : ℂ ↦ b 2) * G ^ 2) 0 := analyticAt_const.mul (hG.pow 2)
    have h4 : AnalyticAt ℂ ((fun _ : ℂ ↦ b 3) * G ^ 3) 0 := analyticAt_const.mul (hG.pow 3)
    have h5 : AnalyticAt ℂ ((fun _ : ℂ ↦ b 4) * G ^ 4) 0 := analyticAt_const.mul (hG.pow 4)
    have h6 : AnalyticAt ℂ (G ^ 5 * (R ∘ G)) 0 := (hG.pow 5).mul hRG
    rw [hdecomp]
    rw [TauCeti.taylorSeries_add ((((h1.add h2).add h3).add h4).add h5) h6,
      TauCeti.taylorSeries_add (((h1.add h2).add h3).add h4) h5,
      TauCeti.taylorSeries_add ((h1.add h2).add h3) h4,
      TauCeti.taylorSeries_add (h1.add h2) h3,
      TauCeti.taylorSeries_add h1 h2,
      TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_mul analyticAt_const hG, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_mul analyticAt_const (hG.pow 2), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hG 2,
      TauCeti.taylorSeries_mul analyticAt_const (hG.pow 3), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hG 3,
      TauCeti.taylorSeries_mul analyticAt_const (hG.pow 4), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hG 4,
      TauCeti.taylorSeries_mul (hG.pow 5) hRG, TauCeti.taylorSeries_pow hG 5]
  have hT2_1 : PowerSeries.coeff 1 (T ^ 2) = 0 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0]
    simp
  have hT2_2 : PowerSeries.coeff 2 (T ^ 2) = c 1 ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0]
    simp [hT_coeff 1, sq]
  have hT2_3 : PowerSeries.coeff 3 (T ^ 2) = 2 * c 1 * c 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0]
    simp [hT_coeff 1, hT_coeff 2]; ring
  have hT2_4 : PowerSeries.coeff 4 (T ^ 2) = 2 * c 1 * c 3 + c 2 ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0]
    simp [hT_coeff 1, hT_coeff 2, hT_coeff 3]; ring
  have hT3_1 : PowerSeries.coeff 1 (T ^ 3) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 3) 1 (by decide)
  have hT3_2 : PowerSeries.coeff 2 (T ^ 3) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 3) 2 (by decide)
  have hT3_3 : PowerSeries.coeff 3 (T ^ 3) = c 1 ^ 3 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0, hT2_1, hT2_2]
    have hT2_0 : PowerSeries.coeff 0 (T ^ 2) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 2) 0 (by decide)
    rw [hT2_0, hT_coeff 1]; ring
  have hT3_4 : PowerSeries.coeff 4 (T ^ 3) = 3 * c 1 ^ 2 * c 2 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0,
      hT2_1, hT2_2, hT2_3]
    have hT2_0 : PowerSeries.coeff 0 (T ^ 2) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 2) 0 (by decide)
    rw [hT2_0, hT_coeff 1, hT_coeff 2]; ring
  have hT4_1 : PowerSeries.coeff 1 (T ^ 4) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 4) 1 (by decide)
  have hT4_2 : PowerSeries.coeff 2 (T ^ 4) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 4) 2 (by decide)
  have hT4_3 : PowerSeries.coeff 3 (T ^ 4) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 4) 3 (by decide)
  have hT4_4 : PowerSeries.coeff 4 (T ^ 4) = c 1 ^ 4 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hT0,
      hT3_1, hT3_2, hT3_3]
    have hT3_0 : PowerSeries.coeff 0 (T ^ 3) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX_dvd 3) 0 (by decide)
    rw [hT3_0, hT_coeff 1]; ring
  have hk : ∀ k < 5, taylorCoeffZero (F ∘ G) k =
      (PowerSeries.C (b 0)).coeff k + b 1 * PowerSeries.coeff k T +
        b 2 * PowerSeries.coeff k (T ^ 2) + b 3 * PowerSeries.coeff k (T ^ 3) +
        b 4 * PowerSeries.coeff k (T ^ 4) := fun k hlt ↦ by
    rw [← coeff_taylorSeries_eq_taylorCoeffZero hFG k, hts_eq]
    simp only [map_add, PowerSeries.coeff_C_mul, hrem_zero k hlt, add_zero]
  have hC_pos : ∀ {k : ℕ}, k ≠ 0 → (PowerSeries.C (b 0)).coeff k = 0 := fun hk0 ↦ by
    simp [PowerSeries.coeff_C, hk0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hk 1 (by decide)
    rw [hC_pos (by decide), hT_coeff 1, hT2_1, hT3_1, hT4_1] at h1
    rw [h1]; dsimp [b, c]; ring
  · have h2 := hk 2 (by decide)
    rw [hC_pos (by decide), hT_coeff 2, hT2_2, hT3_2, hT4_2] at h2
    rw [h2]; dsimp [b, c]; ring
  · have h3 := hk 3 (by decide)
    rw [hC_pos (by decide), hT_coeff 3, hT2_3, hT3_3, hT4_3] at h3
    rw [h3]; dsimp [b, c]; ring
  · have h4 := hk 4 (by decide)
    rw [hC_pos (by decide), hT_coeff 4, hT2_4, hT3_4, hT4_4] at h4
    rw [h4]; dsimp [b, c]; ring

private lemma analyticAt_of_isLocalInverseAtZero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let g₀ : ℂ → ℂ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have := hf_an.analyticAt_localInverse hd
    rwa [hf.map_zero] at this
  have hg₀_inv : IsLocalInverseAtZero f g₀ := by
    refine isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have := hf_an.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at this
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

/-- Zeroth Taylor coefficient of a local holomorphic inverse at `0`: `taylorCoeffZero g 0 = 0`. -/
theorem taylorCoeffZero_localInv_zero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 0 = 0 := by
  have hev := hf.eq_eventuallyEq_of_isLocalInverseAtZero hf.localInvZero_spec hg
  rw [taylorCoeffZero_zero, ← hev.self_of_nhds,
    (isLocalInverseAtZero_iff.mp hf.localInvZero_spec).2.1]

/-- First Taylor coefficient of a local holomorphic inverse at `0`: `taylorCoeffZero g 1 = 1`. -/
theorem taylorCoeffZero_localInv_one {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 1 = 1 := by
  rw [taylorCoeffZero_one, hf.deriv_localInv_zero hg]

/-- Second Taylor coefficient of a local holomorphic inverse at `0`:
`taylorCoeffZero g 2 = -taylorCoeffZero f 2`. -/
theorem taylorCoeffZero_localInv_two {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  simpa [Nat.factorial] using hf.iteratedDeriv_two_localInv_zero_div_two hg

/-- Third Taylor coefficient of a local holomorphic inverse at `0`:
`taylorCoeffZero g 3 = -taylorCoeffZero f 3 + 2 * (taylorCoeffZero f 2) ^ 2`. -/
theorem taylorCoeffZero_localInv_three {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 3 = -taylorCoeffZero f 3 + 2 * (taylorCoeffZero f 2) ^ 2 := by
  have h := hf.iteratedDeriv_three_localInv_zero_div_six hg
  simp only [taylorCoeffZero_def, Nat.factorial]
  linear_combination h

/-- Fourth Taylor coefficient of a local holomorphic inverse at `0`:
`taylorCoeffZero g 4 = -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
5 * (taylorCoeffZero f 2) ^ 3`. -/
theorem taylorCoeffZero_localInv_four {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * (taylorCoeffZero f 2) ^ 3 := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_of_isLocalInverseAtZero hf hg
  have hcomp := taylorCoeffZero_comp_le_four hf_an hg_an (isLocalInverseAtZero_iff.mp hg).2.1
  have hfg4 : taylorCoeffZero (f ∘ g) 4 = 0 := by
    rw [taylorCoeffZero_def, (isLocalInverseAtZero_iff.mp hg).2.2.iteratedDeriv_eq 4]
    have hid4 : iteratedDeriv 4 (id : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
      have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
      simp [hd]
    simp [hid4]
  have hf1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hg1 : taylorCoeffZero g 1 = 1 := taylorCoeffZero_localInv_one hf hg
  have hg2 : taylorCoeffZero g 2 = -taylorCoeffZero f 2 := taylorCoeffZero_localInv_two hf hg
  have hg3 : taylorCoeffZero g 3 = -taylorCoeffZero f 3 + 2 * (taylorCoeffZero f 2) ^ 2 :=
    taylorCoeffZero_localInv_three hf hg
  have h4 := hcomp.2.2.2
  rw [hfg4, hf1, hg1, hg2, hg3] at h4
  linear_combination -h4

/-- **Koebe quarter-disc inverse power series:** for every `f ∈ IsSchlicht`, its global inverse
`Function.invFunOn f (Metric.ball 0 1)` is complex differentiable on `Metric.ball (0 : ℂ) (1 / 4)`
and equals its Taylor series there. -/
theorem hasSum_invFunOn_ball_one_fourth_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
        HasSum (fun n : ℕ ↦ taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) n * w ^ n)
          (Function.invFunOn f (Metric.ball 0 1) w) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' Metric.ball 0 1 :=
    ball_one_fourth_subset_image_of_isSchlicht hf
  have hdiff : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1))
      (Metric.ball 0 (1 / 4)) :=
    (DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).mono hsub
  refine ⟨hdiff, fun w hw ↦ ?_⟩
  exact (Complex.hasSum_taylorSeries_on_ball hdiff hw).congr_fun fun n ↦ by
    simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
    ring

end CompositionAndInverse

/-! ### Geometric-product series expansion and composition coefficients -/

section SeriesComposition

/-- Cauchy-product series expansion of `((1 - w) * (1 - c * w))⁻¹` for `‖w‖ < 1` and
`‖c‖ ≤ 1`. -/
theorem hasSum_inv_one_sub_mul_one_sub_mul {w c : ℂ} (hw : ‖w‖ < 1) (hc : ‖c‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), c ^ k) * w ^ n)
      (((1 - w) * (1 - c * w))⁻¹) := by
  have hcw : ‖c * w‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ < 1 := hw
  have h1 : Summable (fun k : ℕ ↦ ‖(c * w) ^ k‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hcw
  have h2 : Summable (fun k : ℕ ↦ ‖w ^ k‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hw
  have hprod := hasSum_sum_range_mul_of_summable_norm h1 h2
  have htsum1 : ∑' n : ℕ, (c * w) ^ n = (1 - c * w)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hcw).tsum_eq
  have htsum2 : ∑' n : ℕ, w ^ n = (1 - w)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hw).tsum_eq
  rw [htsum1, htsum2, ← mul_inv, mul_comm (1 - c * w) (1 - w)] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]

/-- Finite geometric sum identity `(∑ k ∈ Finset.range (n + 1), c ^ k) = (1 - c ^ (n + 1)) /
(1 - c)` for `c ≠ 1`. -/
theorem sum_range_succ_geom_eq {c : ℂ} (hc : c ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), c ^ k = (1 - c ^ (n + 1)) / (1 - c) := by
  rw [geom_sum_eq hc (n + 1)]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  rw [div_eq_div_iff hc1 h1c]
  ring

/-- Series expansion of `dslope f 0 z` when `dslope f 0 z = ((1 - ω z) * (1 - lam * ω z))⁻¹` on
`Metric.ball (0 : ℂ) 1` for a Schwarz map `ω` and `0 ≤ lam ≤ 1`. -/
theorem hasSum_dslope_of_eq_inv_one_sub_mul {f ω : ℂ → ℂ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (lam : ℂ) ^ k) * (ω z) ^ n)
      (dslope f 0 z) := by
  have hωz : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlam0]
    exact hlam1
  rw [heq z hz]
  exact hasSum_inv_one_sub_mul_one_sub_mul hωz hlam_norm

/-- Positive-index convergent series expansions of `dslope f 0 z - 1`: for normalized analytic
`f`, Schwarz map `ω`, and `0 ≤ lam ≤ 1` with `dslope f 0 z = ((1 - ω z) * (1 - lam * ω z))⁻¹` on
`Metric.ball (0 : ℂ) 1`, both `∑_{n ≥ 1} a_{n+1} z^n` and
`∑_{n ≥ 1} (∑_{k=0}^n lam^k) ω(z)^n` converge to `dslope f 0 z - 1`. -/
theorem hasSum_dslope_sub_one_of_eq_inv_one_sub_mul {f ω : ℂ → ℂ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 2), (lam : ℂ) ^ k) * (ω z) ^ (n + 1))
        (dslope f 0 z - 1) := by
  have h1 := (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ taylorCoeffZero (dslope f 0) n * z ^ n) 1).mpr
    (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_dslope hz)
  rw [Finset.sum_range_one, taylorCoeffZero_zero, hf.dslope_zero, pow_zero, mul_one] at h1
  have h2 := (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (lam : ℂ) ^ k) * (ω z) ^ n) 1).mpr
    (hasSum_dslope_of_eq_inv_one_sub_mul hlam0 hlam1 hω heq hz)
  rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, pow_zero, mul_one] at h2
  refine ⟨h1.congr_fun fun n ↦ ?_, h2⟩
  rw [taylorCoeffZero_succ_eq_dslope hf (n + 1)]

/-- Positive-index quotient series identity for `0 ≤ lam < 1`:
`∑' n, taylorCoeffZero f (n + 2) * z ^ (n + 1) =
∑' n, ((1 - lam ^ (n + 2)) / (1 - lam)) * ω(z) ^ (n + 1)`. -/
theorem tsum_taylorCoeffZero_succ_two_eq_div_of_lt_one {f ω : ℂ → ℂ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∑' n : ℕ, taylorCoeffZero f (n + 2) * z ^ (n + 1) =
      ∑' n : ℕ, ((1 - (lam : ℂ) ^ (n + 2)) / (1 - (lam : ℂ))) * (ω z) ^ (n + 1) := by
  obtain ⟨hL, hR⟩ := hasSum_dslope_sub_one_of_eq_inv_one_sub_mul hlam0 hlam1.le hf hω heq hz
  have hne : (lam : ℂ) ≠ 1 := by
    intro h
    have hreal : lam = 1 := Complex.ofReal_inj.mp (by simpa using h)
    linarith
  have hR' : HasSum (fun n : ℕ ↦ ((1 - (lam : ℂ) ^ (n + 2)) / (1 - (lam : ℂ))) * (ω z) ^ (n + 1))
      (dslope f 0 z - 1) :=
    hR.congr_fun fun n ↦ by rw [← sum_range_succ_geom_eq hne (n + 1)]
  exact hL.tsum_eq.trans hR'.tsum_eq.symm

/-- Second, third, and fourth Taylor coefficients of `f ∈ IsNormalizedAnalytic` satisfying
`dslope f 0 z = ((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1` for a Schwarz map
`ω` and `0 ≤ lam ≤ 1`. -/
theorem taylorCoeffZero_eq_of_dslope_eq_inv_one_sub_mul {f ω : ℂ → ℂ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) :
    taylorCoeffZero f 2 = (1 + (lam : ℂ)) * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 =
        (1 + (lam : ℂ)) * taylorCoeffZero ω 2 +
          (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * (taylorCoeffZero ω 1) ^ 2 ∧
      taylorCoeffZero f 4 =
        (1 + (lam : ℂ)) * taylorCoeffZero ω 3 +
          2 * (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3) * (taylorCoeffZero ω 1) ^ 3 := by
  let F : ℂ → ℂ := fun w ↦ ((1 - w) * (1 - (lam : ℂ) * w))⁻¹
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlam0]
    exact hlam1
  have hF_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (lam : ℂ) ^ k) * w ^ n) (F w) :=
    fun w hw ↦ hasSum_inv_one_sub_mul_one_sub_mul (mem_ball_zero_iff.mp hw) hlam_norm
  have hF_coeff : ∀ n : ℕ, taylorCoeffZero F n = ∑ k ∈ Finset.range (n + 1), (lam : ℂ) ^ k :=
    fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hF_sum n
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    refine ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id |>.mul
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (lam : ℂ)).mul differentiableOn_id))).inv fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw1).ne_zero
    have hlamw : ‖(lam : ℂ) * w‖ < 1 := by
      rw [norm_mul]
      calc ‖(lam : ℂ)‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 := hw1
    exact mul_ne_zero h1w (isUnit_one_sub_of_norm_lt_one hlamw).ne_zero
  have hF_an : AnalyticAt ℂ F 0 :=
    hF_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hcomp := taylorCoeffZero_comp_le_four hF_an hω_an hω.map_zero
  have hdslope_ev : dslope f 0 =ᶠ[𝓝 (0 : ℂ)] F ∘ ω := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact heq z hz
  have hshift : ∀ k : ℕ, taylorCoeffZero f (k + 1) = taylorCoeffZero (F ∘ ω) k := fun k ↦ by
    rw [taylorCoeffZero_succ_eq_dslope hf k, taylorCoeffZero_def, taylorCoeffZero_def,
      hdslope_ev.iteratedDeriv_eq k]
  have hF1 : taylorCoeffZero F 1 = 1 + (lam : ℂ) := by
    rw [hF_coeff 1, Finset.sum_range_succ, Finset.sum_range_one]; simp
  have hF2 : taylorCoeffZero F 2 = 1 + (lam : ℂ) + (lam : ℂ) ^ 2 := by
    rw [hF_coeff 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hF3 : taylorCoeffZero F 3 = 1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 := by
    rw [hF_coeff 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hshift 1, hcomp.1, hF1]
  · rw [hshift 2, hcomp.2.1, hF1, hF2]
  · rw [hshift 3, hcomp.2.2.1, hF1, hF2, hF3]

end SeriesComposition

end Papers.arxiv_2104_11588
