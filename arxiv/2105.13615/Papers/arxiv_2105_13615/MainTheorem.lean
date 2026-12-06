module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_13615.AntiConcentration
public import Papers.arxiv_2105_13615.Defs
public import Papers.arxiv_2105_13615.MatrixDecomposition
public import Papers.arxiv_2105_13615.Phases
public import Papers.arxiv_2105_13615.PlankRounding
public import Papers.arxiv_2105_13615.ProductAntichain

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Phase III Rounding, Main Lower Bound, and Asymptotic Corollaries

This module completes the formalization of Gal Yehuda and Amir Yehudayoff,
*A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`, Sections 1, 1.1, and 2.4):

- **Phase III (`exists_phaseThree_assignment`)**: For sufficiently large `n` and
  `k ≤ n^{0.52} / 10`, given a matrix decomposition `d : MatrixDecomp V` and partial assignments
  `u₂ : ↥d.N₂ → ℝ` and `u₁ : ↥d.N₃ → ℝ`, Bang's plank lemma (`exists_bang_signVec`),
  linear-algebraic vertex rounding (`exists_linear_rounding`), and a two-regime randomized rounding
  analysis on `Measure.pi (fun c ↦ signCoordMeasure (w c))` (Bernstein's inequality for
  low-variance rows and product-measure linear-form anti-concentration for high-variance rows)
  produce `u₃ ∈ {-1, 1}^{N₁}` avoiding every hyperplane in `K₃`.
- **Main lower bound (`exists_threshold_essentialCover_size_gt` and
  `exists_threshold_minEssentialCoverSize_gt`)**: Combining `exists_matrix_decomp` with Phases I–III
  yields an uncovered vertex of `{-1, 1}^n` whenever `k ≤ n^{0.52} / 10` and `n` is sufficiently
  large, establishing `k > n^{0.52} / 10` for every essential cover of `{-1, 1}^n` and hence
  `minEssentialCoverSize n > n^{0.52} / 10`.
- **Asymptotic and witness corollaries**:
  - `essentialCoverSize_omega`: explicit `Ω(n^{0.52})` lower bound on `minEssentialCoverSize n`.
  - `isBigO_rpow_minEssentialCoverSize`: `(n : ℝ)^{0.52} =O[Filter.atTop] minEssentialCoverSize n`.
  - `isBigO_rpow_minEssentialCoverSize_sq`:
    `(n : ℝ)^{1.04} =O[Filter.atTop] minEssentialCoverSize (n ^ 2)`.
  - `exists_essentialCover_above_threshold`: joint existence of essential covers `(v, μ)` of
    `{-1, 1}^n` satisfying `n^{0.52} / 10 < k ≤ n + 1`.

## Main declarations

- `Papers.arxiv_2105_13615.exists_phaseThree_assignment`
- `Papers.arxiv_2105_13615.exists_threshold_essentialCover_size_gt`
- `Papers.arxiv_2105_13615.exists_threshold_minEssentialCoverSize_gt`
- `Papers.arxiv_2105_13615.essentialCoverSize_omega`
- `Papers.arxiv_2105_13615.isBigO_rpow_minEssentialCoverSize`
- `Papers.arxiv_2105_13615.isBigO_rpow_minEssentialCoverSize_sq`
- `Papers.arxiv_2105_13615.exists_essentialCover_above_threshold`

## Source correspondence

- `main.tex`:
  - Section 2.4 (`Phase III`, `Claim 7`, ``, lines 377–530):
    `exists_phaseThree_assignment`.
  - Section 1 (`Theorem*`, line 155) and Section 2.4 (lines 390–401):
    `exists_threshold_essentialCover_size_gt`, `exists_threshold_minEssentialCoverSize_gt`,
    `essentialCoverSize_omega`, `isBigO_rpow_minEssentialCoverSize`,
    `exists_essentialCover_above_threshold`.
  - Section 1.1 (`Applications`, lines 184–213): `isBigO_rpow_minEssentialCoverSize_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset ENNReal Matrix

/-! ### 1. Threshold and probabilistic rounding helpers for Phase III -/

section PhaseThreeHelpers

private lemma measurable_dotProduct_left {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ x ⬝ᵥ v) := by
  simp_rw [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

private lemma measurable_dotProduct_right {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ v ⬝ᵥ x) := by
  simp_rw [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma integral_eval_signCoordMeasure {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ c : ι, |w c| ≤ 1) (c : ι) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x : ι → ℝ, g (x c) ∂Measure.pi fun j : ι ↦ signCoordMeasure (w j)) =
      ((1 + w c) / 2) * g 1 + ((1 - w c) / 2) * g (-1) := by
  let μW : Measure (ι → ℝ) := Measure.pi fun j : ι ↦ signCoordMeasure (w j)
  have hev := measurePreserving_eval (fun j : ι ↦ signCoordMeasure (w j)) c
  have h1 : (∫ t : ℝ, g t ∂signCoordMeasure (w c)) = ∫ x : ι → ℝ, g (Function.eval c x) ∂μW := by
    rw [← hev.map_eq, integral_map (measurable_pi_apply c).aemeasurable hg.aestronglyMeasurable]
  change ∫ x : ι → ℝ, g (Function.eval c x) ∂μW = _
  rw [← h1, integral_signCoordMeasure (hw c)]

private lemma exists_good_signVec_of_measureReal_lt_one {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1)
    {E : Set (ι → ℝ)} (hE_meas : MeasurableSet E) (hE_lt : (Measure.pi μ).real E < 1) :
    ∃ z : ι → ℝ, SignCube.IsSignVec z ∧ z ∉ E := by
  have hae : ∀ᵐ z ∂Measure.pi μ, SignCube.IsSignVec z := ae_isSignVec_pi_of_sign_support hsupp
  rw [ae_iff] at hae
  by_contra hall; push Not at hall
  have hsub : Eᶜ ⊆ {z : ι → ℝ | ¬ SignCube.IsSignVec z} := fun z hz hsign ↦ hz (hall z hsign)
  have hE_one : Measure.pi μ E = 1 :=
    (prob_compl_eq_zero_iff hE_meas).mp (measure_mono_null hsub hae)
  have hreal_one : (Measure.pi μ).real E = 1 := by
    rw [measureReal_def, hE_one, ENNReal.toReal_one]
  linarith

private lemma exists_phaseThree_threshold :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) *
          (2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 200)) / 4)) < 1 / 2 ∧
        (n : ℝ) ^ ((173 : ℝ) / 1000) * (6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000)) < 1 / 2 := by
  let B : ℝ := max (8 * (200 * Real.log 1600 + 2)) 13
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let M : ℕ := max 1000 (Nat.ceil (B ^ (2000 : ℝ)) + 1)
  refine ⟨M, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hnB : Nat.ceil (B ^ (2000 : ℝ)) + 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hB_le_2000 : B ≤ (n : ℝ) ^ ((1 : ℝ) / 2000) := by
    have h1 : B ^ (2000 : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (B ^ (2000 : ℝ)) ≤ n by omega))
    calc B = (B ^ (2000 : ℝ)) ^ ((1 : ℝ) / 2000) := by rw [← Real.rpow_mul hB_pos.le]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2000) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) h1 (by norm_num)
  have hB_le_200 : B ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    hB_le_2000.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num))
  refine ⟨?_, ?_⟩
  · set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 200)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hnpos _
    have ht_ge : 8 * (200 * Real.log 1600 + 2) ≤ t := (le_max_left _ _).trans hB_le_200
    have hlog_n : Real.log (n : ℝ) = 200 * Real.log t := by
      dsimp [t]; rw [Real.log_rpow hnpos]; ring
    have hlog_t : Real.log t ≤ Real.log 1600 + t / 1600 := by
      have hdiv_pos : 0 < t / 1600 := by positivity
      calc Real.log t = Real.log (1600 * (t / 1600)) := by ring_nf
        _ = Real.log 1600 + Real.log (t / 1600) := Real.log_mul (by norm_num) hdiv_pos.ne'
        _ ≤ Real.log 1600 + (t / 1600 - 1) :=
            add_le_add_right (Real.log_le_sub_one_of_pos hdiv_pos) _
        _ ≤ Real.log 1600 + t / 1600 := by linarith
    have hexp_le : Real.log (n : ℝ) + (-t / 4) ≤ -2 := by linarith
    have hpref_le : ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * 2 ≤ Real.exp (Real.log (n : ℝ)) := by
      rw [Real.exp_log hnpos]
      have hpow_le : (n : ℝ) ^ ((52 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
      rw [Real.rpow_one] at hpow_le; linarith
    have hexp_bound : Real.exp (Real.log (n : ℝ) + (-t / 4)) < 1 / 2 := by
      calc Real.exp (Real.log (n : ℝ) + (-t / 4)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr hexp_le
        _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
        _ ≤ ((2 : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (Real.add_one_le_exp 2)
        _ < 1 / 2 := by norm_num
    calc ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * (2 * Real.exp (-t / 4))
        = (((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * 2) * Real.exp (-t / 4) := by ring
      _ ≤ Real.exp (Real.log (n : ℝ)) * Real.exp (-t / 4) :=
          mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (n : ℝ) + (-t / 4)) := (Real.exp_add _ _).symm
      _ < 1 / 2 := hexp_bound
  · have h13_le : (13 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2000) := (le_max_right _ _).trans hB_le_2000
    have hpow_eq :
        (n : ℝ) ^ ((173 : ℝ) / 1000) * (6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000)) =
          6 / (n : ℝ) ^ ((1 : ℝ) / 2000) := by
      have hmul : (n : ℝ) ^ ((173 : ℝ) / 1000) * (n : ℝ) ^ (-(1735 : ℝ) / 10000) =
          ((n : ℝ) ^ ((1 : ℝ) / 2000))⁻¹ := by
        rw [← Real.rpow_add hnpos, ← Real.rpow_neg hnpos.le]; congr 1; norm_num
      rw [show (n : ℝ) ^ ((173 : ℝ) / 1000) * (6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000)) =
        6 * ((n : ℝ) ^ ((173 : ℝ) / 1000) * (n : ℝ) ^ (-(1735 : ℝ) / 10000)) by ring,
        hmul, ← div_eq_mul_inv]
    rw [hpow_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma bernstein_low_var_row_bound {dim : ℕ} {n : ℕ} (hn : 1000 ≤ n)
    {w vRow : Fin dim → ℝ} (hw_box : ∀ c : Fin dim, |w c| ≤ 1)
    (hv_le_one : ∀ c : Fin dim, |vRow c| ≤ 1) {γ : ℝ}
    (hbang : (n : ℝ) ^ ((78 : ℝ) / 1000) ≤ |w ⬝ᵥ vRow - γ|)
    (hvar_low : ∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2 ≤ (n : ℝ) ^ ((151 : ℝ) / 1000)) :
    (Measure.pi fun c : Fin dim ↦ signCoordMeasure (w c)).real
        {x' : Fin dim → ℝ | x' ⬝ᵥ vRow = γ} ≤
      2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 200)) / 4) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let θ : ℝ := (n : ℝ) ^ ((78 : ℝ) / 1000)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hnpos _
  let μW : Measure (Fin dim → ℝ) := Measure.pi fun c : Fin dim ↦ signCoordMeasure (w c)
  let X : Fin dim → (Fin dim → ℝ) → ℝ := fun c x' ↦ (x' c - w c) * vRow c
  have hX_indep : iIndepFun X μW :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp
      (fun c (t : ℝ) ↦ (t - w c) * vRow c)
      (fun _ ↦ (measurable_id.sub measurable_const).mul measurable_const)
  have hX_meas : ∀ c ∈ (Finset.univ : Finset (Fin dim)), AEMeasurable (X c) μW := fun c _ ↦
    (((measurable_pi_apply c).sub measurable_const).mul measurable_const).aemeasurable
  have hX_mean : ∀ c ∈ (Finset.univ : Finset (Fin dim)), μW[X c] = 0 := fun c _ ↦ by
    change ∫ x' : Fin dim → ℝ, (x' c - w c) * vRow c ∂(Measure.pi fun j ↦ signCoordMeasure (w j)) =
      0
    rw [integral_eval_signCoordMeasure hw_box c (g := fun t : ℝ ↦ (t - w c) * vRow c)
      ((measurable_id.sub measurable_const).mul measurable_const)]; ring
  have hae_sign : ∀ᵐ x' ∂μW, SignCube.IsSignVec x' :=
    ae_isSignVec_pi_of_sign_support (fun c ↦ signCoordMeasure_support (w c))
  have hX_bound : ∀ c ∈ (Finset.univ : Finset (Fin dim)), ∀ᵐ x' ∂μW, |X c x'| ≤ 2 :=
    fun c _ ↦ by
      filter_upwards [hae_sign] with x' hx'
      dsimp only [X]; rw [abs_mul]
      have h1 : |x' c - w c| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [(abs_eq_one_of_isSignVec hx' c).le, hw_box c])
      exact (mul_le_mul h1 (hv_le_one c) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
  have hX_sq : ∑ c ∈ (Finset.univ : Finset (Fin dim)), ∫ x', X c x' ^ 2 ∂μW =
      ∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ∫ x' : Fin dim → ℝ, ((x' c - w c) * vRow c) ^ 2
      ∂(Measure.pi fun j ↦ signCoordMeasure (w j)) = _
    rw [integral_eval_signCoordMeasure hw_box c (g := fun t : ℝ ↦ ((t - w c) * vRow c) ^ 2)
      (((measurable_id.sub measurable_const).mul measurable_const).pow_const 2)]; ring
  have hsub : {x' : Fin dim → ℝ | x' ⬝ᵥ vRow = γ} ⊆
      {x' : Fin dim → ℝ | θ ≤ |∑ c ∈ (Finset.univ : Finset (Fin dim)), X c x'|} := by
    intro x' hx'; simp only [Set.mem_ofPred_eq] at hx' ⊢
    have hsum_eq : ∑ c ∈ (Finset.univ : Finset (Fin dim)), X c x' = x' ⬝ᵥ vRow - w ⬝ᵥ vRow := by
      simp only [X, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hsum_eq, hx', abs_sub_comm]; exact hbang
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (bernstein_two_sided_le hX_indep hX_meas hX_mean hX_bound (by norm_num) hθ_pos).trans ?_
  rw [hX_sq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hθ_le : θ ≤ (n : ℝ) ^ ((151 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
  have hden_pos : 0 < 2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3) := by
    have hv_nn : 0 ≤ ∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2 := Finset.sum_nonneg fun c _ ↦
      mul_nonneg (sub_nonneg.mpr (by nlinarith [abs_le.mp (hw_box c)])) (sq_nonneg _)
    linarith
  have hden_le : 2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3) ≤
      4 * (n : ℝ) ^ ((151 : ℝ) / 1000) := by linarith
  have hθ_sq : θ ^ 2 = (n : ℝ) ^ ((156 : ℝ) / 1000) := by
    dsimp [θ]; rw [sq, ← Real.rpow_add hnpos]; norm_num
  have hfrac_ge : (n : ℝ) ^ ((1 : ℝ) / 200) / 4 ≤
      θ ^ 2 / (2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3)) := by
    have h1 : (n : ℝ) ^ ((156 : ℝ) / 1000) =
        (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ ((151 : ℝ) / 1000) := by
      rw [← Real.rpow_add hnpos]; norm_num
    have hp : (n : ℝ) ^ ((151 : ℝ) / 1000) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
    calc (n : ℝ) ^ ((1 : ℝ) / 200) / 4
        = (n : ℝ) ^ ((156 : ℝ) / 1000) / (4 * (n : ℝ) ^ ((151 : ℝ) / 1000)) := by
          rw [h1]; field_simp [hp]
      _ ≤ θ ^ 2 / (2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3)) := by
          rw [hθ_sq]; exact div_le_div_of_nonneg_left (Real.rpow_nonneg hnpos.le _) hden_pos hden_le
  linarith [show -θ ^ 2 / (2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3)) =
    -(θ ^ 2 / (2 * ((∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) + 2 * θ / 3))) by ring,
    show -((n : ℝ) ^ ((1 : ℝ) / 200)) / 4 = -((n : ℝ) ^ ((1 : ℝ) / 200) / 4) by ring]

private lemma antichain_high_var_row_bound {dim : ℕ} {n : ℕ} (hn : 1000 ≤ n)
    {w vRow : Fin dim → ℝ} (hw_box : ∀ c : Fin dim, |w c| ≤ 1)
    (hv_col_l2 : ∀ c : Fin dim, vRow c ^ 2 ≤ (n : ℝ) ^ (-(196 : ℝ) / 1000)) {γ : ℝ}
    (hvar_high : (n : ℝ) ^ ((151 : ℝ) / 1000) < ∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2) :
    (Measure.pi fun c : Fin dim ↦ signCoordMeasure (w c)).real
        {x' : Fin dim → ℝ | x' ⬝ᵥ vRow = γ} ≤
      6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let J : Finset (Fin dim) := Finset.univ.filter fun c : Fin dim ↦ vRow c ≠ 0
  let μJ : ↥J → Measure ℝ := fun c ↦ signCoordMeasure (w c.1)
  let vJ : ↥J → ℝ := fun c ↦ vRow c.1
  have hsuppJ : ∀ c : ↥J, μJ c ({1, -1} : Set ℝ) = 1 := fun c ↦ signCoordMeasure_support (w c.1)
  have hvJ_nz : ∀ c : ↥J, vJ c ≠ 0 := fun c ↦ (Finset.mem_filter.mp c.2).2
  have hsum_J : ∑ c : Fin dim, (1 - w c ^ 2) * vRow c ^ 2 =
      ∑ c : ↥J, (1 - w c.1 ^ 2) * vRow c.1 ^ 2 := by
    rw [Finset.sum_coe_sort J (fun c ↦ (1 - w c ^ 2) * vRow c ^ 2)]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hcJ ↦ ?_
    have hv0 : vRow c = 0 := by
      by_contra hne; exact hcJ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
    simp [hv0]
  have hvarJ_eq : Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] =
      ∑ c : ↥J, (1 - w c.1 ^ 2) :=
    variance_sum_pi_signCoordMeasure (fun c : ↥J ↦ hw_box c.1)
  have hvar_gt : (n : ℝ) ^ ((347 : ℝ) / 1000) <
      Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] := by
    have hle_prod : ∑ c : ↥J, (1 - w c.1 ^ 2) * vRow c.1 ^ 2 ≤
        Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] * (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
      rw [hvarJ_eq, Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hv_col_l2 c.1) (by nlinarith [abs_le.mp (hw_box c.1)])
    have hlt1 : (n : ℝ) ^ ((151 : ℝ) / 1000) <
        Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] * (n : ℝ) ^ (-(196 : ℝ) / 1000) :=
      (hsum_J ▸ hvar_high).trans_le hle_prod
    have hpos196 : 0 < (n : ℝ) ^ ((196 : ℝ) / 1000) := Real.rpow_pos_of_pos hnpos _
    calc (n : ℝ) ^ ((347 : ℝ) / 1000)
        = (n : ℝ) ^ ((151 : ℝ) / 1000) * (n : ℝ) ^ ((196 : ℝ) / 1000) := by
          rw [← Real.rpow_add hnpos]; norm_num
      _ < (Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] *
            (n : ℝ) ^ (-(196 : ℝ) / 1000)) * (n : ℝ) ^ ((196 : ℝ) / 1000) :=
          mul_lt_mul_of_pos_right hlt1 hpos196
      _ = Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] := by
          rw [mul_assoc, ← Real.rpow_add hnpos]; norm_num
  have hvar_pos : 0 < Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ] :=
    lt_trans (Real.rpow_pos_of_pos hnpos _) hvar_gt
  let embJ : ↥J ↪ Fin dim := ⟨Subtype.val, Subtype.val_injective⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun c : Fin dim ↦ signCoordMeasure (w c)) embJ
  have hset_eq : {x' : Fin dim → ℝ | x' ⬝ᵥ vRow = γ} =
      (fun x' : Fin dim → ℝ ↦ fun c : ↥J ↦ x' (embJ c)) ⁻¹' {y : ↥J → ℝ | vJ ⬝ᵥ y = γ} := by
    have hsum_x' : ∀ x' : Fin dim → ℝ,
        ∑ c : Fin dim, x' c * vRow c = ∑ c : ↥J, vRow c.1 * x' c.1 := fun x' ↦ by
      rw [Finset.sum_coe_sort J (fun c ↦ vRow c * x' c)]
      have hsub : ∑ c ∈ J, vRow c * x' c = ∑ c : Fin dim, vRow c * x' c := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hcJ ↦ ?_
        have hv0 : vRow c = 0 := by
          by_contra hne; exact hcJ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
        simp [hv0]
      rw [hsub]; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    ext x'; simp only [Set.mem_preimage, Set.mem_ofPred_eq, dotProduct, vJ, embJ, hsum_x']; rfl
  have hmeasJ : MeasurableSet {y : ↥J → ℝ | vJ ⬝ᵥ y = γ} :=
    (measurable_dotProduct_right vJ) (measurableSet_singleton γ)
  have hmap_real :
      (Measure.pi fun c : Fin dim ↦ signCoordMeasure (w c)).real
          ((fun x' : Fin dim → ℝ ↦ fun c : ↥J ↦ x' (embJ c)) ⁻¹' {y : ↥J → ℝ | vJ ⬝ᵥ y = γ}) =
        (Measure.pi μJ).real {y : ↥J → ℝ | vJ ⬝ᵥ y = γ} := by
    change _ = (Measure.pi fun c : ↥J ↦ signCoordMeasure (w (embJ c))).real _
    simp only [measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hmeasJ]
  rw [hset_eq, hmap_real]
  refine (dotProduct_eq_pi_measure_le_of_ne_zero hsuppJ hvar_pos hvJ_nz γ).trans ?_
  have hsqrt_le : (n : ℝ) ^ ((1735 : ℝ) / 10000) ≤
      Real.sqrt (Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ]) := by
    calc (n : ℝ) ^ ((1735 : ℝ) / 10000)
        = Real.sqrt ((n : ℝ) ^ ((347 : ℝ) / 1000)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]; norm_num
      _ ≤ Real.sqrt (Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ]) :=
          Real.sqrt_le_sqrt hvar_gt.le
  calc 6 / Real.sqrt (Var[fun z : ↥J → ℝ ↦ ∑ c : ↥J, z c; Measure.pi μJ])
      ≤ 6 / (n : ℝ) ^ ((1735 : ℝ) / 10000) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hnpos _) hsqrt_le
    _ = 6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hnpos.le]; norm_num

end PhaseThreeHelpers

/-! ### 2. Phase III coordinate selection on `N₁` -/

section PhaseThree

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for all `n ≥ N₀`,
`k ≤ n^{0.52} / 10`, every shift vector `μ : Fin k → ℝ`, every structured matrix decomposition
`d : MatrixDecomp V`, and all partial coordinate assignments `u₂ : ↥d.N₂ → ℝ` and
`u₁ : ↥d.N₃ → ℝ`, there exists a sign assignment `u₃ : ↥d.N₁ → ℝ` satisfying
`SignCube.IsSignVec u₃` that avoids every hyperplane in `d.K₃`. -/
theorem exists_phaseThree_assignment :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ {V : Fin k → Fin n → ℝ} (μ : Fin k → ℝ) (d : MatrixDecomp V),
          (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10 →
          ∀ (u₂ : ↥d.N₂ → ℝ) (u₁ : ↥d.N₃ → ℝ),
            ∃ u₃ : ↥d.N₁ → ℝ, SignCube.IsSignVec u₃ ∧
              ∀ i ∈ d.K₃,
                (∑ j : ↥d.N₁, u₃ j * V i j.1) +
                  (∑ j : ↥d.N₂, u₂ j * V i j.1) +
                  (∑ j : ↥d.N₃, u₁ j * V i j.1) ≠ μ i := by
  classical
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_phaseThree_threshold
  refine ⟨N₀, hN₀_ge, fun {n k} hn {V} μ d hk u₂ u₁ ↦ ?_⟩
  have hn1000 : 1000 ≤ n := hN₀_ge.trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hasymp_low, hasymp_high⟩ := hN₀ n hn
  let m : ℕ := d.K₃.card
  let dim : ℕ := d.N₁.card
  by_cases hm0 : m = 0
  · refine ⟨fun _ : ↥d.N₁ ↦ 1, isSignVec_one ↥d.N₁, fun i hi ↦ ?_⟩
    simp [Finset.card_eq_zero.mp hm0] at hi
  · let eK : Fin m ≃ ↥d.K₃ := d.K₃.equivFin.symm
    let eN : Fin dim ≃ ↥d.N₁ := d.N₁.equivFin.symm
    let V' : Matrix (Fin m) (Fin dim) ℝ :=
      Matrix.of fun r c ↦ d.φ (eK r).1 * V (eK r).1 (eN c).1
    have hV' : ∀ (r : Fin m) (c : Fin dim), V' r c = d.φ (eK r).1 * V (eK r).1 (eN c).1 :=
      fun _ _ ↦ rfl
    let M : Matrix (Fin m) (Fin m) ℝ := V' * V'ᵀ
    let prevSum : Fin m → ℝ := fun r ↦
      (∑ j : ↥d.N₂, u₂ j * V (eK r).1 j.1) + (∑ j : ↥d.N₃, u₁ j * V (eK r).1 j.1)
    let γ : Fin m → ℝ := fun r ↦ d.φ (eK r).1 * (μ (eK r).1 - prevSum r)
    let θ : ℝ := (n : ℝ) ^ ((78 : ℝ) / 1000)
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hnpos _
    have hM_symm : M.IsSymm := by ext r₁ r₂; simp [M, Matrix.mul_apply, mul_comm]
    have hM_diag : ∀ r : Fin m, M r r = 1 := fun r ↦ by
      dsimp [M]; rw [Matrix.mul_apply]
      have hsq : ∑ c : Fin dim, V' r c * (V'ᵀ) c r =
          d.φ (eK r).1 ^ 2 * ∑ j ∈ d.N₁, V (eK r).1 j ^ 2 := by
        simp_rw [Matrix.transpose_apply, hV']
        rw [← Finset.sum_coe_sort d.N₁ (fun j ↦ V (eK r).1 j ^ 2), ← Equiv.sum_comp eN,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsq]; exact d.φ_norm (eK r).1 (eK r).2
    obtain ⟨ε, hε_sign, hbang_M⟩ := exists_bang_signVec hM_symm hM_diag γ hθ_pos.le
    let z : Fin dim → ℝ := fun c ↦ θ * ∑ r : Fin m, V' r c * ε r
    have hz_box : ∀ c : Fin dim, |z c| ≤ 1 := fun c ↦ by
      dsimp [z]; rw [abs_mul, abs_of_pos hθ_pos]
      have htri : |∑ r : Fin m, V' r c * ε r| ≤ ∑ r : Fin m, |V' r c| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun r _ ↦ by
            rw [abs_mul, abs_eq_one_of_isSignVec hε_sign r, mul_one])
      have hlinf : ∑ r : Fin m, |V' r c| ≤ (n : ℝ) ^ (-(78 : ℝ) / 1000) := by
        have hsum_eq : ∑ r : Fin m, |V' r c| = ∑ i ∈ d.K₃, |d.φ i * V i (eN c).1| := by
          simp_rw [hV']
          rw [← Finset.sum_coe_sort d.K₃ (fun i ↦ |d.φ i * V i (eN c).1|), ← Equiv.sum_comp eK]
        rw [hsum_eq]; exact (d.K₃_small_linf (eN c).1 (eN c).2).le
      calc θ * |∑ r : Fin m, V' r c * ε r| ≤ θ * (n : ℝ) ^ (-(78 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left (htri.trans hlinf) hθ_pos.le
        _ = 1 := by dsimp [θ]; rw [← Real.rpow_add hnpos]; norm_num
    obtain ⟨w, hw_dot, hw_box, hw_nonTight⟩ := exists_linear_rounding V' hz_box
    have hw_bang : ∀ r : Fin m, θ ≤ |w ⬝ᵥ V' r - γ r| := fun r ↦ by
      rw [hw_dot r]
      have hdot_z : z ⬝ᵥ V' r = θ * (M *ᵥ ε) r := by
        have hmv : (M *ᵥ ε) r = ∑ r' : Fin m, (∑ c : Fin dim, V' r c * V' r' c) * ε r' := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          dsimp [M]; rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
        rw [hmv, dotProduct]; simp only [z, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hdot_z]; exact hbang_M r
    let μW : Measure (Fin dim → ℝ) := Measure.pi fun c : Fin dim ↦ signCoordMeasure (w c)
    let BadEvent : Fin m → Set (Fin dim → ℝ) := fun r ↦ {x' : Fin dim → ℝ | x' ⬝ᵥ V' r = γ r}
    let K₃_low : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦
      ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 ≤ (n : ℝ) ^ ((151 : ℝ) / 1000)
    let K₃_high : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦
      (n : ℝ) ^ ((151 : ℝ) / 1000) < ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2
    have hv_col_l2 : ∀ (r : Fin m) (c : Fin dim), V' r c ^ 2 ≤ (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
      intro r c
      have hterm : V' r c ^ 2 ≤ ∑ i ∈ d.K₃, d.φ i ^ 2 * V i (eN c).1 ^ 2 := by
        rw [show V' r c ^ 2 = d.φ (eK r).1 ^ 2 * V (eK r).1 (eN c).1 ^ 2 by rw [hV']; ring]
        exact Finset.single_le_sum (f := fun i ↦ d.φ i ^ 2 * V i (eN c).1 ^ 2)
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (eK r).2
      exact hterm.trans (d.K₃_small_l2 (eN c).1 (eN c).2).le
    have hv_le_one : ∀ (r : Fin m) (c : Fin dim), |V' r c| ≤ 1 := fun r c ↦ by
      have hsq1 : V' r c ^ 2 ≤ 1 := by
        have h1 : V' r c ^ 2 ≤ d.φ (eK r).1 ^ 2 * ∑ j ∈ d.N₁, V (eK r).1 j ^ 2 := by
          rw [show V' r c ^ 2 = d.φ (eK r).1 ^ 2 * V (eK r).1 (eN c).1 ^ 2 by rw [hV']; ring]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (eN c).2) (sq_nonneg _)
        linarith [d.φ_norm (eK r).1 (eK r).2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ d.K₃).trans_eq (Fintype.card_fin k)
    have hlow_union : μW.real (⋃ r ∈ K₃_low, BadEvent r) < 1 / 2 := by
      refine (measureReal_biUnion_finset_le K₃_low BadEvent).trans_lt ?_
      have hsum_le : ∑ r ∈ K₃_low, μW.real (BadEvent r) ≤
          (K₃_low.card : ℝ) * (2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 200)) / 4)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun r hr ↦
          bernstein_low_var_row_bound hn1000 hw_box (hv_le_one r) (hw_bang r)
            (Finset.mem_filter.mp hr).2
      have hcard_le : (K₃_low.card : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10 :=
        (Nat.cast_le.mpr ((Finset.card_le_univ K₃_low).trans_eq (Fintype.card_fin m))).trans
          (hm_le_k.trans hk)
      exact hsum_le.trans_lt
        ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_lt hasymp_low)
    have hhigh_card : (K₃_high.card : ℝ) ≤ (n : ℝ) ^ ((173 : ℝ) / 1000) := by
      let N₀_w : Finset (Fin dim) := Finset.univ.filter fun c : Fin dim ↦ w c ≠ 1 ∧ w c ≠ -1
      have hdouble_sum :
          ∑ r ∈ K₃_high, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 ≤
            (n : ℝ) ^ ((324 : ℝ) / 1000) := by
        have hsub_r : ∑ r ∈ K₃_high, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 ≤
            ∑ r : Fin m, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun c _ ↦
              mul_nonneg (by nlinarith [abs_le.mp (hw_box c)]) (sq_nonneg _)
        have hswap : ∑ r : Fin m, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 =
            ∑ c ∈ N₀_w, (1 - w c ^ 2) * ∑ r : Fin m, V' r c ^ 2 := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; symm
          refine Finset.sum_subset
            (f := fun c : Fin dim ↦ (1 - w c ^ 2) * ∑ r : Fin m, V' r c ^ 2)
            (Finset.subset_univ N₀_w) fun c _ hcN ↦ ?_
          have htight : w c = 1 ∨ w c = -1 := by
            simp only [N₀_w, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not] at hcN; exact hcN
          rcases htight with h1 | h1 <;> simp [h1]
        have hcol_ub : ∑ c ∈ N₀_w, (1 - w c ^ 2) * ∑ r : Fin m, V' r c ^ 2 ≤
            (N₀_w.card : ℝ) * (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have h2 : ∑ r : Fin m, V' r c ^ 2 ≤ (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
            have hsum_eq : ∑ r : Fin m, V' r c ^ 2 =
                ∑ i ∈ d.K₃, d.φ i ^ 2 * V i (eN c).1 ^ 2 := by
              simp_rw [hV']
              rw [← Finset.sum_coe_sort d.K₃ (fun i ↦ d.φ i ^ 2 * V i (eN c).1 ^ 2),
                ← Equiv.sum_comp eK]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hsum_eq]; exact (d.K₃_small_l2 (eN c).1 (eN c).2).le
          exact (mul_le_mul (by linarith [sq_nonneg (w c)]) h2
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hN₀_le : (N₀_w.card : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) := by
          have hp : 0 ≤ (n : ℝ) ^ ((52 : ℝ) / 100) := Real.rpow_nonneg hnpos.le _
          have hcard_m : N₀_w.card ≤ m := hw_nonTight.trans_eq (Fintype.card_fin m)
          exact (Nat.cast_le.mpr hcard_m).trans (hm_le_k.trans (hk.trans (by linarith)))
        calc ∑ r ∈ K₃_high, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2
            ≤ (N₀_w.card : ℝ) * (n : ℝ) ^ (-(196 : ℝ) / 1000) := hsub_r.trans (hswap ▸ hcol_ub)
          _ ≤ (n : ℝ) ^ ((52 : ℝ) / 100) * (n : ℝ) ^ (-(196 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right hN₀_le (Real.rpow_nonneg hnpos.le _)
          _ = (n : ℝ) ^ ((324 : ℝ) / 1000) := by rw [← Real.rpow_add hnpos]; norm_num
      have hlb_high : (K₃_high.card : ℝ) * (n : ℝ) ^ ((151 : ℝ) / 1000) ≤
          ∑ r ∈ K₃_high, ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2.le
      have hsplit : (n : ℝ) ^ ((324 : ℝ) / 1000) =
          (n : ℝ) ^ ((173 : ℝ) / 1000) * (n : ℝ) ^ ((151 : ℝ) / 1000) := by
        rw [← Real.rpow_add hnpos]; norm_num
      exact le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hnpos _)
    have hhigh_union : μW.real (⋃ r ∈ K₃_high, BadEvent r) < 1 / 2 := by
      refine (measureReal_biUnion_finset_le K₃_high BadEvent).trans_lt ?_
      have hsum_le : ∑ r ∈ K₃_high, μW.real (BadEvent r) ≤
          (K₃_high.card : ℝ) * (6 * (n : ℝ) ^ (-(1735 : ℝ) / 10000)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun r hr ↦
          antichain_high_var_row_bound hn1000 hw_box (hv_col_l2 r) (Finset.mem_filter.mp hr).2
      exact hsum_le.trans_lt
        ((mul_le_mul_of_nonneg_right hhigh_card (by positivity)).trans_lt hasymp_high)
    let E_all : Set (Fin dim → ℝ) := (⋃ r ∈ K₃_low, BadEvent r) ∪ (⋃ r ∈ K₃_high, BadEvent r)
    have hunion_lt : μW.real E_all < 1 := by
      have h1 := measureReal_union_le (μ := μW)
        (⋃ r ∈ K₃_low, BadEvent r) (⋃ r ∈ K₃_high, BadEvent r)
      linarith
    have hmeas_all : MeasurableSet E_all :=
      (Finset.measurableSet_biUnion K₃_low fun r _ ↦
        (measurable_dotProduct_left (V' r)) (measurableSet_singleton (γ r))).union
      (Finset.measurableSet_biUnion K₃_high fun r _ ↦
        (measurable_dotProduct_left (V' r)) (measurableSet_singleton (γ r)))
    obtain ⟨z₃, hz₃_sign, hz₃_good⟩ := exists_good_signVec_of_measureReal_lt_one
      (fun c ↦ signCoordMeasure_support (w c)) hmeas_all hunion_lt
    refine ⟨fun j : ↥d.N₁ ↦ z₃ (eN.symm j),
      (SignCube.isSignVec_iff _).mpr fun j ↦
        (SignCube.isSignVec_iff z₃).mp hz₃_sign (eN.symm j),
      fun i hi ↦ ?_⟩
    let r : Fin m := eK.symm ⟨i, hi⟩
    have hr_eq : (eK r).1 = i := congrArg Subtype.val (eK.apply_symm_apply ⟨i, hi⟩)
    have hnot_bad : z₃ ∉ BadEvent r := fun hmem ↦ by
      by_cases hlow : ∑ c : Fin dim, (1 - w c ^ 2) * V' r c ^ 2 ≤ (n : ℝ) ^ ((151 : ℝ) / 1000)
      · exact hz₃_good (Or.inl (Set.mem_biUnion
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlow⟩) hmem))
      · push Not at hlow
        exact hz₃_good (Or.inr (Set.mem_biUnion
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlow⟩) hmem))
    intro heq; apply hnot_bad
    simp only [BadEvent, Set.mem_ofPred_eq, dotProduct, hV', γ, prevSum, hr_eq]
    have hsum1 : ∑ c : Fin dim, z₃ c * (d.φ i * V i (eN c).1) =
        d.φ i * ∑ j : ↥d.N₁, z₃ (eN.symm j) * V i j.1 := by
      rw [← Equiv.sum_comp eN, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [eN.symm_apply_apply]; ring
    rw [hsum1]; linear_combination d.φ i * heq

end PhaseThree

/-! ### 3. Main lower bound and asymptotic corollaries -/

section MainResults

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for every `n ≥ N₀` and
every essential cover `(v, μ)` of `{-1, 1}^n` by `k` hyperplanes, `n^{0.52} / 10 < k`. -/
theorem exists_threshold_essentialCover_size_gt :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ {v : Fin k → Fin n → ℝ} {μ : Fin k → ℝ},
          SignCube.IsEssentialCover v μ →
          (n : ℝ) ^ ((52 : ℝ) / 100) / 10 < (k : ℝ) := by
  classical
  obtain ⟨N₁, hN₁_ge, hDecomp⟩ := exists_matrix_decomp
  obtain ⟨N₂, _, hPhase2⟩ := exists_phaseTwo_assignment
  obtain ⟨N₃, _, hPhase3⟩ := exists_phaseThree_assignment
  refine ⟨max N₁ (max N₂ N₃), hN₁_ge.trans (le_max_left _ _), fun {n k} hn {v μ} hcov ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : 1 ≤ n := by have := hN₁_ge.trans hn1; omega
  by_contra hle; push Not at hle
  obtain ⟨d⟩ := hDecomp hn1 hcov hle
  obtain ⟨u₁, hu₁_sign, hu₁_K₁⟩ := exists_phaseOne_assignment hn_pos hcov d
  obtain ⟨u₂, hu₂_sign, hu₂_K₂, hu₂_K₄⟩ := hPhase2 hn2 μ d hle u₁
  obtain ⟨u₃, hu₃_sign, hu₃_K₃⟩ := hPhase3 hn3 μ d hle u₂ u₁
  let u : Fin n → ℝ := fun j ↦
    if hj₁ : j ∈ d.N₁ then u₃ ⟨j, hj₁⟩
    else if hj₂ : j ∈ d.N₂ then u₂ ⟨j, hj₂⟩
    else if hj₃ : j ∈ d.N₃ then u₁ ⟨j, hj₃⟩
    else 1
  have hu_sign : SignCube.IsSignVec u := (SignCube.isSignVec_iff u).mpr fun j ↦ by
    dsimp [u]; split_ifs with hj₁ hj₂ hj₃
    · exact (SignCube.isSignVec_iff u₃).mp hu₃_sign ⟨j, hj₁⟩
    · exact (SignCube.isSignVec_iff u₂).mp hu₂_sign ⟨j, hj₂⟩
    · exact (SignCube.isSignVec_iff u₁).mp hu₁_sign ⟨j, hj₃⟩
    · exact Or.inl rfl
  have hdot_split : ∀ i : Fin k,
      v i ⬝ᵥ u =
        (∑ j : ↥d.N₁, u₃ j * v i j.1) +
          (∑ j : ↥d.N₂, u₂ j * v i j.1) +
          (∑ j : ↥d.N₃, u₁ j * v i j.1) := fun i ↦ by
    have hdisj12_3 : Disjoint (d.N₁ ∪ d.N₂) d.N₃ :=
      Finset.disjoint_union_left.mpr ⟨d.disj_N₁₃, d.disj_N₂₃⟩
    rw [dotProduct, ← d.union_N, Finset.sum_union hdisj12_3, Finset.sum_union d.disj_N₁₂]
    congr 1
    · congr 1
      · rw [← Finset.sum_coe_sort d.N₁ (fun j ↦ v i j * u j)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2, mul_comm]
      · rw [← Finset.sum_coe_sort d.N₂ (fun j ↦ v i j * u j)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hnot1 : j.1 ∉ d.N₁ := Finset.disjoint_right.mp d.disj_N₁₂ j.2
          simp [u, hnot1, j.2, mul_comm]
    · rw [← Finset.sum_coe_sort d.N₃ (fun j ↦ v i j * u j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have hnot1 : j.1 ∉ d.N₁ := Finset.disjoint_right.mp d.disj_N₁₃ j.2
        have hnot2 : j.1 ∉ d.N₂ := Finset.disjoint_right.mp d.disj_N₂₃ j.2
        simp [u, hnot1, hnot2, j.2, mul_comm]
  have hmiss : ∀ i : Fin k, v i ⬝ᵥ u ≠ μ i := fun i ↦ by
    have hi_mem : i ∈ d.K₁ ∪ d.K₂ ∪ d.K₃ ∪ d.K₄ := by rw [d.union_K]; exact Finset.mem_univ i
    rw [hdot_split i]
    rcases Finset.mem_union.mp hi_mem with hi123 | hi4
    · rcases Finset.mem_union.mp hi123 with hi12 | hi3
      · rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · have hz1 : ∑ j : ↥d.N₁, u₃ j * v i j.1 = 0 := Finset.sum_eq_zero fun j _ ↦ by
            simp [d.K₁_zero i hi1 j.1 (Finset.mem_union_left _ j.2)]
          have hz2 : ∑ j : ↥d.N₂, u₂ j * v i j.1 = 0 := Finset.sum_eq_zero fun j _ ↦ by
            simp [d.K₁_zero i hi1 j.1 (Finset.mem_union_right _ j.2)]
          rw [hz1, hz2, zero_add, zero_add]; exact hu₁_K₁ i hi1
        · have hz1 : ∑ j : ↥d.N₁, u₃ j * v i j.1 = 0 := Finset.sum_eq_zero fun j _ ↦ by
            simp [d.K₂_zero_N₁ i hi2 j.1 j.2]
          rw [hz1, zero_add]; exact hu₂_K₂ i hi2
      · exact hu₃_K₃ i hi3
    · have hstrict := hu₂_K₄ i hi4 hu₃_sign
      intro heq
      have hneg : ∑ j : ↥d.N₁, u₃ j * v i j.1 =
          -((∑ j : ↥d.N₂, u₂ j * v i j.1) + (∑ j : ↥d.N₃, u₁ j * v i j.1) - μ i) := by linarith
      rw [hneg, abs_neg] at hstrict; exact lt_irrefl _ hstrict
  obtain ⟨hcov_all, _, _⟩ := (SignCube.isEssentialCover_iff_forall_isSignVec v μ).mp hcov
  obtain ⟨i, hi_cov⟩ := hcov_all u hu_sign
  exact hmiss i hi_cov

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for every `n ≥ N₀`,
`n^{0.52} / 10 < minEssentialCoverSize n`. -/
theorem exists_threshold_minEssentialCoverSize_gt :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        (n : ℝ) ^ ((52 : ℝ) / 100) / 10 < (minEssentialCoverSize n : ℝ) := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_threshold_essentialCover_size_gt
  refine ⟨N₀, hN₀_ge, fun {n} hn ↦ ?_⟩
  obtain ⟨v, μ, hcov⟩ := exists_minEssentialCoverSize_cover n
  exact hN₀ hn hcov

/-- Asymptotic polynomial lower bound on the minimum essential cover size of `{-1, 1}^n`: there
exist `c > 0` and `N₀ : ℕ` such that `c * n^{0.52} ≤ minEssentialCoverSize n` for all `n ≥ N₀`. -/
theorem essentialCoverSize_omega :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      c * (n : ℝ) ^ ((52 : ℝ) / 100) ≤ (minEssentialCoverSize n : ℝ) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_minEssentialCoverSize_gt
  exact ⟨(1 : ℝ) / 10, by norm_num, N₀, fun hn ↦ by linarith [(hN₀ hn).le]⟩

/-- Landau big-O formulation of the main lower bound: `(n : ℝ)^{0.52}` is bounded by a constant
multiple of `minEssentialCoverSize n` along `Filter.atTop`. -/
theorem isBigO_rpow_minEssentialCoverSize :
    (fun n : ℕ ↦ (n : ℝ) ^ ((52 : ℝ) / 100)) =O[Filter.atTop]
      (fun n : ℕ ↦ (minEssentialCoverSize n : ℝ)) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_minEssentialCoverSize_gt
  refine IsBigO.of_bound 10 (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith [(hN₀ hn).le]

/-- Landau big-O lower bound for essential covers over an `n × n` variable grid:
`(n : ℝ)^{1.04} =O[Filter.atTop] minEssentialCoverSize (n ^ 2)`. -/
theorem isBigO_rpow_minEssentialCoverSize_sq :
    (fun n : ℕ ↦ (n : ℝ) ^ ((104 : ℝ) / 100)) =O[Filter.atTop]
      (fun n : ℕ ↦ (minEssentialCoverSize (n ^ 2) : ℝ)) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_minEssentialCoverSize_gt
  refine IsBigO.of_bound 10 (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hn2 : N₀ ≤ n ^ 2 := hn.trans (Nat.le_self_pow (by norm_num) n)
  have hpow : ((n ^ 2 : ℕ) : ℝ) ^ ((52 : ℝ) / 100) = (n : ℝ) ^ ((104 : ℝ) / 100) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith [(hN₀ hn2).le]

/-- Joint non-vacuity and tightness witness: there exists `N₀ ≥ 1000` such that for every
`n ≥ N₀`, there exists an essential cover `(v, μ)` of `{-1, 1}^n` of size `k` satisfying
`n^{0.52} / 10 < k ≤ n + 1`. -/
theorem exists_essentialCover_above_threshold :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (k : ℕ) (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ),
          SignCube.IsEssentialCover v μ ∧
          (n : ℝ) ^ ((52 : ℝ) / 100) / 10 < (k : ℝ) ∧
          k ≤ n + 1 := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_threshold_minEssentialCoverSize_gt
  refine ⟨N₀, hN₀_ge, fun n hn ↦ ?_⟩
  obtain ⟨v, μ, hcov⟩ := exists_minEssentialCoverSize_cover n
  exact ⟨minEssentialCoverSize n, v, μ, hcov, hN₀ hn, minEssentialCoverSize_le_succ n⟩

end MainResults

end Papers.arxiv_2105_13615
