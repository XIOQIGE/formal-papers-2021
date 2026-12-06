module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.LeastSquaresFixedLemmas

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Fixed-Dimension OLS Analysis: Theorem 2 (`arXiv:2106.02589`)

Formalization of Section 2.2 and Appendix A.5 (`Theorem 2`, `main.tex:249--258`) of
`arXiv:2106.02589`, building on `Papers.arxiv_2106_02589.LeastSquaresFixedWLLN` and
`Papers.arxiv_2106_02589.LeastSquaresFixedLemmas` (which export Lemma 1, the triangular `L¹`
Khinchin WLLN, Lemma 4, and Lemma 5):

* `twoCluster_delta_pos`, `twoClusterS2Repaired_unit_eq`, `twoClusterS1_unit_eq`,
  `twoCluster_kappa_lt_one`: exact unit-mean two-cluster variance expressions and `κ < 1`.
* `theorem2_avgCondVar_ratio_tendstoInProb`: `mergedAvgCondVar / ensembleAvgCondVar →_P κ < 1`
  for `2 ≤ p`, unit means `μ₁ ≠ ±μ₂`, and `0 < l₁ < 1`, `l₂ = 1 - l₁`.
* `theorem2_exStar_strict_lt` and `theorem2_exStar_strict_lt_multivariateGaussian`: strict
  expectation inequality `E[lim (n * mergedCondVar)] < E[lim (n * ensembleOptCondVar)]` over
  `x_* ~ N(0, I_p)`, proved via strict Cauchy--Schwarz at `x₀ = μ₁ + μ₂` and positive Gaussian
  measure of open neighborhoods.
* Boundary counterexamples: `theorem2_conditional_xStar_counterexample` (failure without `E_{x_*}`),
  `theorem2_dim_one_counterexample` (`p = 1` gives ratio `1`), and
  `theorem2_collinear_counterexample` (`μ₂ = ±μ₁` gives ratio `1`).

## Source correspondence

* `main.tex` (`arXiv:2106.02589`):
  - Section 2.2 & Appendix A.5 (Theorem 2, lines 249--258, 785--814)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Theorem 2: Fixed-Dimension Merging Strictly Beats IVW Ensembling -/

section Theorem2

/-- Positivity of `δ = l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂)²)` for non-collinear unit vectors `μ₁, μ₂`
and `0 < l₁ < 1`, `l₂ = 1 - l₁`. -/
theorem twoCluster_delta_pos {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₁_lt : l₁ < 1)
    (hl₂ : l₂ = 1 - l₁) {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂) :
    0 < l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂) ^ 2) := by
  set c : ℝ := μ₁ ⬝ᵥ μ₂
  have hnn : 0 ≤ (μ₁ - c • μ₂) ⬝ᵥ (μ₁ - c • μ₂) :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hexp : (μ₁ - c • μ₂) ⬝ᵥ (μ₁ - c • μ₂) = 1 - c ^ 2 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hμ₁, hμ₂, dotProduct_comm μ₂ μ₁]
    change 1 - c * c - (c * c - c * (c * 1)) = 1 - c ^ 2
    ring
  have hle : c ^ 2 ≤ 1 := by linarith
  have hne_sq : c ^ 2 ≠ 1 := by
    intro hsq
    rcases sq_eq_one_iff.mp hsq with hc1 | hcm1
    · have hzero : (μ₁ - μ₂) ⬝ᵥ (μ₁ - μ₂) = 0 := by
        rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hμ₁, hμ₂, dotProduct_comm μ₂ μ₁]
        change 1 - c - (c - 1) = 0
        rw [hc1]
        ring
      have hvec : μ₁ - μ₂ = 0 := by
        ext j
        have hsum0 : ∑ i : Fin p, (μ₁ i - μ₂ i) ^ 2 = 0 := by
          simpa only [dotProduct, Pi.sub_apply, sq] using hzero
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum0
        exact sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))
      exact hne (sub_eq_zero.mp hvec)
    · have hzero : (μ₁ + μ₂) ⬝ᵥ (μ₁ + μ₂) = 0 := by
        rw [dotProduct_add, add_dotProduct, add_dotProduct, hμ₁, hμ₂, dotProduct_comm μ₂ μ₁]
        change 1 + c + (c + 1) = 0
        rw [hcm1]
        ring
      have hvec : μ₁ + μ₂ = 0 := by
        ext j
        have hsum0 : ∑ i : Fin p, (μ₁ i + μ₂ i) ^ 2 = 0 := by
          simpa only [dotProduct, Pi.add_apply, sq] using hzero
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum0
        exact sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))
      exact hne_neg (eq_neg_of_add_eq_zero_left hvec)
  have h1c : 0 < 1 - c ^ 2 := sub_pos.mpr (lt_of_le_of_ne hle hne_sq)
  have hl₂_pos : 0 < l₂ := by linarith
  exact mul_pos (mul_pos hl₁ hl₂_pos) h1c

/-- Exact simplification of `twoClusterS2Repaired` for unit vectors `μ₁, μ₂` with `l₁ + l₂ = 1`:
`twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 = (p - 2) + 3 / (2 + δ)`. -/
theorem twoClusterS2Repaired_unit_eq (p : ℕ) {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hl_sum : l₁ + l₂ = 1) {μ₁ μ₂ : Fin p → ℝ} (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) :
    twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 =
      ((p : ℝ) - 2) + 3 / (2 + l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂) ^ 2)) := by
  set c : ℝ := μ₁ ⬝ᵥ μ₂
  set δ : ℝ := l₁ * l₂ * (1 - c ^ 2)
  have hnn : 0 ≤ (μ₁ - c • μ₂) ⬝ᵥ (μ₁ - c • μ₂) :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hc2 : c ^ 2 ≤ 1 := by
    have hexp : (μ₁ - c • μ₂) ⬝ᵥ (μ₁ - c • μ₂) = 1 - c ^ 2 := by
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hμ₁, hμ₂, dotProduct_comm μ₂ μ₁]
      change 1 - c * c - (c * c - c * (c * 1)) = 1 - c ^ 2
      ring
    linarith
  have hδ_nn : 0 ≤ δ := mul_nonneg (mul_nonneg hl₁ hl₂) (sub_nonneg.mpr hc2)
  have hd₁_pos : 0 < 1 + l₁ := by linarith
  have h2δ_pos : 0 < 2 + δ := by linarith
  have hden_eq : 1 + l₂ - (l₁ * l₂ / (1 + l₁)) * c ^ 2 = (2 + δ) / (1 + l₁) := by
    have hl₂_eq : l₂ = 1 - l₁ := by linarith
    dsimp [δ]
    rw [hl₂_eq]
    field_simp [hd₁_pos.ne']
    ring
  rw [twoClusterS2Repaired_def, hμ₁, hμ₂]
  simp only [mul_one]
  change 1⁻¹ * ((p : ℝ) - l₁ / (1 + l₁) -
    (l₂ - (2 * l₁ * l₂ / (1 + l₁)) * c ^ 2 + (l₂ * l₁ ^ 2 / (1 + l₁) ^ 2) * c ^ 2) /
      (1 + l₂ - (l₁ * l₂ / (1 + l₁)) * c ^ 2)) =
    ((p : ℝ) - 2) + 3 / (2 + δ)
  have hl₂_eq : l₂ = 1 - l₁ := by linarith
  rw [hden_eq]
  dsimp only [δ] at h2δ_pos ⊢
  rw [hl₂_eq] at h2δ_pos ⊢
  field_simp [hd₁_pos.ne', h2δ_pos.ne']
  ring

/-- Exact simplification of `twoClusterS1` for unit vectors `μ₁, μ₂` with `l₁ + l₂ = 1`:
`twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 = p - 1/2`. -/
theorem twoClusterS1_unit_eq {p : ℕ} (hp : 0 < p) {l₁ l₂ : ℝ} (hl_sum : l₁ + l₂ = 1)
    {μ₁ μ₂ : Fin p → ℝ} (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) :
    twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 = (p : ℝ) - 1 / 2 := by
  rw [twoClusterS1_def, hμ₁, hμ₂]
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden : ((p : ℝ) - 1) * (1 + 1) * (1 + 1) + 1 + l₁ * 1 + l₂ * 1 =
      4 * ((p : ℝ) - 1) + 2 := by
    linarith
  have hsum1 : 1 + l₂ * 1 + l₁ * 1 = 2 := by linarith
  have hnum : ((p : ℝ) - 1) * (1 + l₂ * 1 + l₁ * 1) + 1 = 2 * ((p : ℝ) - 1) + 1 := by
    rw [hsum1]
    ring
  have hden_pos : 0 < 4 * ((p : ℝ) - 1) + 2 := by linarith
  rw [hden, hnum]
  field_simp [hden_pos.ne']
  ring

/-- Ratio bound `κ < 1` for Theorem 2 (`main.tex:249--258`). -/
theorem twoCluster_kappa_lt_one {p : ℕ} (hp : 2 ≤ p) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₁_lt : l₁ < 1)
    (hl₂ : l₂ = 1 - l₁) {μ₁ μ₂ : Fin p → ℝ} (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1)
    (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂) :
    let δ := l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂) ^ 2)
    let κ := 1 - 3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ))
    twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 / twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 = κ ∧ κ < 1 := by
  have hδ := twoCluster_delta_pos hl₁ hl₁_lt hl₂ hμ₁ hμ₂ hne hne_neg
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : 0 < p := by omega
  have hl_sum : l₁ + l₂ = 1 := by linarith
  have hl₂_pos : 0 < l₂ := by linarith
  rw [twoClusterS2Repaired_unit_eq p hl₁.le hl₂_pos.le hl_sum hμ₁ hμ₂,
    twoClusterS1_unit_eq hp_pos hl_sum hμ₁ hμ₂]
  set δ : ℝ := l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂) ^ 2)
  have h2p1 : 0 < 2 * (p : ℝ) - 1 := by linarith
  have h2δ : 0 < 2 + δ := by linarith
  have heq : (((p : ℝ) - 2) + 3 / (2 + δ)) / ((p : ℝ) - 1 / 2) =
      1 - 3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ)) := by
    have hne1 : (p : ℝ) - 1 / 2 ≠ 0 := by linarith
    have hne2 : (2 * (p : ℝ) - 1) * (2 + δ) ≠ 0 := mul_ne_zero h2p1.ne' h2δ.ne'
    rw [div_eq_iff hne1]
    apply mul_right_cancel₀ hne2
    calc
      (((p : ℝ) - 2) + 3 / (2 + δ)) * ((2 * (p : ℝ) - 1) * (2 + δ))
          = ((p : ℝ) - 2) * (2 * (p : ℝ) - 1) * (2 + δ) +
              (3 / (2 + δ) * (2 + δ)) * (2 * (p : ℝ) - 1) := by ring
      _ = ((p : ℝ) - 2) * (2 * (p : ℝ) - 1) * (2 + δ) + 3 * (2 * (p : ℝ) - 1) := by
            rw [div_mul_cancel₀ _ h2δ.ne']
      _ = ((p : ℝ) - 1 / 2) * ((2 * (p : ℝ) - 1) * (2 + δ) - 3 * δ) := by ring
      _ = (1 * ((2 * (p : ℝ) - 1) * (2 + δ)) -
              (3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ))) * ((2 * (p : ℝ) - 1) * (2 + δ))) *
            ((p : ℝ) - 1 / 2) := by
            rw [div_mul_cancel₀ _ hne2]
            ring
      _ = (1 - 3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ))) * ((p : ℝ) - 1 / 2) *
            ((2 * (p : ℝ) - 1) * (2 + δ)) := by ring
  refine ⟨heq, ?_⟩
  have hpos_diff : 0 < 3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ)) := by positivity
  linarith

/-- **Theorem 2(a) (`main.tex:249--258`)**: for `2 ≤ p`, unit vectors
`μ₁ ≠ ±μ₂`, and `0 < l₁ < 1`, `l₂ = 1 - l₁`, the ratio of trace-averaged conditional variances
`mergedAvgCondVar / ensembleAvgCondVar` converges in probability to `κ < 1`. -/
theorem theorem2_avgCondVar_ratio_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (hp : 2 ≤ p)
    {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₁_lt : l₁ < 1) (hl₂ : l₂ = 1 - l₁)
    (hn : Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop)
    (hprop₀ : Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁))
    (hprop₁ : Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂))
    {ν : Fin 2 → Measure (Fin p → ℝ)} {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂)
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    let δ := l₁ * l₂ * (1 - (μ₁ ⬝ᵥ μ₂) ^ 2)
    let κ := 1 - 3 * δ / ((2 * (p : ℝ) - 1) * (2 + δ))
    κ < 1 ∧
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ κ) := by
  have hp_pos : 0 < p := by omega
  have hl₂_pos : 0 < l₂ := by linarith
  have hl_sum : l₁ + l₂ = 1 := by linarith
  let l : Fin 2 → ℝ := ![l₁, l₂]
  have hl : ∀ t : Fin 2, 0 < l t := fun t ↦ by fin_cases t <;> assumption
  have hn' : Tendsto (fun N ↦ ∑ t : Fin 2, m N t) atTop atTop := by
    simpa only [Fin.sum_univ_two] using hn
  have hprop : ∀ t : Fin 2,
      Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin 2, (m N s : ℝ))) atTop (𝓝 (l t)) := fun t ↦ by
    fin_cases t
    · simpa [l, Fin.sum_univ_two] using hprop₀
    · simpa [l, Fin.sum_univ_two] using hprop₁
  have hm_lim := tendstoInMeasure_mul_mergedAvgCondVar hl hn' hprop hmem hmean hcov hlaw hindep
  have he_lim := tendstoInMeasure_mul_ensembleAvgCondVar (by decide : 0 < 2) hp_pos hl hn' hprop
    hmem hmean hcov hlaw hindep
  have hme_eq : (1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace =
      twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 := by
    have hsum : 1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) =
        1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂ := by
      simp only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    rw [hsum]
    exact twoCluster_merged_limit_eq_s2Repaired hl₁.le hl₂_pos.le μ₁ μ₂
  have hee_eq :
      (∑ t : Fin 2, l t * ((1 + Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace)⁻¹)⁻¹ =
      twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := by
    simpa only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one] using
      twoCluster_ensemble_limit_eq_s1 hp_pos hl₁ hl₂_pos hl_sum μ₁ μ₂
  rw [hme_eq] at hm_lim
  rw [hee_eq] at he_lim
  obtain ⟨hκ_eq, hκ_lt⟩ := twoCluster_kappa_lt_one hp hl₁ hl₁_lt hl₂ hμ₁ hμ₂ hne hne_neg
  have hs₁_pos : 0 < twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 :=
    twoClusterS1_pos hp_pos hl₁ hl₂_pos hl_sum μ₁ μ₂
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hdiv := tendstoInMeasure_div_const hs₁_pos.ne' hm_lim he_lim
    (fun N ↦ (aemeasurable_mergedAvgCondVar (hX_meas N)).const_mul _)
    (fun N ↦ (aemeasurable_ensembleAvgCondVar (hX_meas N)).const_mul _)
  rw [hκ_eq] at hdiv
  refine ⟨hκ_lt, ?_⟩
  refine hdiv.congr' ((hn.eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  have hn_pos : (0 : ℝ) < ∑ t : Fin 2, (m N t : ℝ) := by
    simpa only [Fin.sum_univ_two, Nat.cast_add] using
      (by exact_mod_cast hN : (0 : ℝ) < (m N 0 + m N 1 : ℕ))
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- Pointwise asymptotic limit of `n * mergedCondVar X x_*` as a function of `x_*`. -/
@[nolint defsWithUnderscore]
def twoClusterLimMerged {p : ℕ} (l₁ l₂ : ℝ) (μ₁ μ₂ xStar : Fin p → ℝ) : ℝ :=
  xStar ⬝ᵥ ((1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ xStar)

lemma twoClusterLimMerged_def {p : ℕ} (l₁ l₂ : ℝ) (μ₁ μ₂ xStar : Fin p → ℝ) :
    twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar =
      xStar ⬝ᵥ
        ((1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ xStar) := by
  rfl

/-- Pointwise asymptotic limit of `n * ensembleOptCondVar X x_*` as a function of `x_*`. -/
@[nolint defsWithUnderscore]
def twoClusterLimEnsemble {p : ℕ} (l₁ l₂ : ℝ) (μ₁ μ₂ xStar : Fin p → ℝ) : ℝ :=
  by classical exact
    if xStar = 0 then 0
    else (l₁ * (xStar ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ xStar))⁻¹ +
      l₂ * (xStar ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ xStar))⁻¹)⁻¹

lemma twoClusterLimEnsemble_def {p : ℕ} (l₁ l₂ : ℝ) (μ₁ μ₂ xStar : Fin p → ℝ) :
    twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar =
      (by classical exact
        if xStar = 0 then 0
        else (l₁ * (xStar ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ xStar))⁻¹ +
          l₂ * (xStar ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ xStar))⁻¹)⁻¹) := by rfl

private lemma twoCluster_AM_posDef {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (μ₁ μ₂ : Fin p → ℝ) :
    (1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂).PosDef := by
  have hsum : 1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂ =
      1 + ∑ t : Fin 2, ![l₁, l₂] t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  rw [hsum]
  refine posDef_one_add_sum_smul_vecMulVec (c := ![l₁, l₂]) (fun t ↦ ?_) ![μ₁, μ₂]
  fin_cases t <;> assumption

private lemma quadForm_inv_pos {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    {x : Fin p → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  rw [← star_trivial x]
  exact hA.inv.dotProduct_mulVec_pos hx

private lemma twoClusterLimMerged_le_and_strict_cond {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hl_sum : l₁ + l₂ = 1) (μ₁ μ₂ x : Fin p → ℝ) :
    twoClusterLimMerged l₁ l₂ μ₁ μ₂ x ≤ twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x ∧
      (x ≠ 0 →
        twoClusterLimMerged l₁ l₂ μ₁ μ₂ x = twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x →
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
            c₁ • ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x) =
              c₂ • ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x)) := by
  classical
  by_cases hx : x = 0
  · subst hx
    simp [twoClusterLimMerged_def, twoClusterLimEnsemble_def]
  set A₁ : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec μ₁ μ₁
  set A₂ : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec μ₂ μ₂
  set AM : Matrix (Fin p) (Fin p) ℝ := 1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂
  have hA₁ : A₁.PosDef := posDef_one_add_vecMulVec μ₁
  have hA₂ : A₂.PosDef := posDef_one_add_vecMulVec μ₂
  have hAM : AM.PosDef := twoCluster_AM_posDef hl₁.le hl₂.le μ₁ μ₂
  have hAM_decomp : AM = l₁ • A₁ + l₂ • A₂ := by
    ext j k
    simp only [AM, A₁, A₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> nlinarith [hl_sum]
  set y : Fin p → ℝ := AM⁻¹ *ᵥ x
  set u₁ : Fin p → ℝ := A₁⁻¹ *ᵥ x
  set u₂ : Fin p → ℝ := A₂⁻¹ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hAx : AM *ᵥ y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAM.det_pos.ne'),
        Matrix.one_mulVec]
    rw [hy0, Matrix.mulVec_zero] at hAx
    exact hx hAx.symm
  have hfM_pos : 0 < twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := quadForm_inv_pos hAM hx
  have ha₁_pos : 0 < x ⬝ᵥ u₁ := quadForm_inv_pos hA₁ hx
  have ha₂_pos : 0 < x ⬝ᵥ u₂ := quadForm_inv_pos hA₂ hx
  have hb₁_pos : 0 < y ⬝ᵥ (A₁ *ᵥ y) := by
    rw [← star_trivial y]
    exact hA₁.dotProduct_mulVec_pos hy_ne
  have hb₂_pos : 0 < y ⬝ᵥ (A₂ *ᵥ y) := by
    rw [← star_trivial y]
    exact hA₂.dotProduct_mulVec_pos hy_ne
  have hstep : ∀ {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef),
      let u := A⁻¹ *ᵥ x
      let b := y ⬝ᵥ (A *ᵥ y)
      0 < b →
        (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u)⁻¹ ≤ b ∧
          ((twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u)⁻¹ = b →
            u = (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x / b) • y) := by
    intro A hA u b hb
    have hAu : A *ᵥ u = x := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        Matrix.one_mulVec]
    have hAsymm : Aᵀ = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
    have huAy : u ⬝ᵥ (A *ᵥ y) = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by
      calc u ⬝ᵥ (A *ᵥ y) = (u ᵥ* A) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = (A *ᵥ u) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose, hAsymm]
        _ = x ⬝ᵥ y := by rw [hAu]
        _ = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := rfl
    have hyAu : y ⬝ᵥ (A *ᵥ u) = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by
      rw [hAu, dotProduct_comm]
      rfl
    have huAu : u ⬝ᵥ (A *ᵥ u) = x ⬝ᵥ u := by rw [hAu, dotProduct_comm]
    set α : ℝ := twoClusterLimMerged l₁ l₂ μ₁ μ₂ x / b
    set d : Fin p → ℝ := u - α • y
    have hquad : d ⬝ᵥ (A *ᵥ d) = (x ⬝ᵥ u) - (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 / b := by
      dsimp only [d]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, huAu, huAy, hyAu]
      change x ⬝ᵥ u - α * twoClusterLimMerged l₁ l₂ μ₁ μ₂ x -
          (α * twoClusterLimMerged l₁ l₂ μ₁ μ₂ x - α * (α * b)) = _
      dsimp only [α]
      field_simp [hb.ne']
      ring
    have hnn : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
      rw [← star_trivial d]
      exact hA.posSemidef.dotProduct_mulVec_nonneg d
    have ha_pos : 0 < x ⬝ᵥ u := quadForm_inv_pos hA hx
    have hle : (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u)⁻¹ ≤ b := by
      have h1 : (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 ≤ (x ⬝ᵥ u) * b := by
        have _hsub0 : 0 ≤ (x ⬝ᵥ u) - (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 / b := by
          linarith [hquad]
        exact (div_le_iff₀ hb).mp (by linarith)
      rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ ha_pos]
      linarith
    refine ⟨hle, fun heq ↦ ?_⟩
    have hzero : d ⬝ᵥ (A *ᵥ d) = 0 := by
      rw [hquad]
      have hmul : (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 = (x ⬝ᵥ u) * b := by
        rw [← heq]
        field_simp [ha_pos.ne']
      rw [hmul]
      field_simp [hb.ne']
      ring
    have hd0 : d = 0 := by
      by_contra hdne
      have hpos := hA.dotProduct_mulVec_pos hdne
      rw [show star d = d from rfl, hzero] at hpos
      exact lt_irrefl 0 hpos
    exact sub_eq_zero.mp hd0
  obtain ⟨hle₁, heq₁⟩ := hstep hA₁ hb₁_pos
  obtain ⟨hle₂, heq₂⟩ := hstep hA₂ hb₂_pos
  have hsum_yAM : l₁ * (y ⬝ᵥ (A₁ *ᵥ y)) + l₂ * (y ⬝ᵥ (A₂ *ᵥ y)) =
      twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by
    have hAy : AM *ᵥ y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAM.det_pos.ne'),
        Matrix.one_mulVec]
    calc l₁ * (y ⬝ᵥ (A₁ *ᵥ y)) + l₂ * (y ⬝ᵥ (A₂ *ᵥ y))
        = y ⬝ᵥ ((l₁ • A₁ + l₂ • A₂) *ᵥ y) := by
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul]
      _ = y ⬝ᵥ (AM *ᵥ y) := by rw [← hAM_decomp]
      _ = y ⬝ᵥ x := by rw [hAy]
      _ = x ⬝ᵥ y := dotProduct_comm y x
  have hcomb : (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹) ≤
      twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by
    calc (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹)
        = l₁ * ((twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u₁)⁻¹) +
            l₂ * ((twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u₂)⁻¹) := by ring
      _ ≤ l₁ * (y ⬝ᵥ (A₁ *ᵥ y)) + l₂ * (y ⬝ᵥ (A₂ *ᵥ y)) :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ hl₁.le)
              (mul_le_mul_of_nonneg_left hle₂ hl₂.le)
      _ = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := hsum_yAM
  have hden_pos : 0 < l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹ :=
    add_pos (mul_pos hl₁ (inv_pos.mpr ha₁_pos)) (mul_pos hl₂ (inv_pos.mpr ha₂_pos))
  have hx_ite : (if x = 0 then (0 : ℝ)
        else (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹)⁻¹) =
      (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹)⁻¹ :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hle_res : twoClusterLimMerged l₁ l₂ μ₁ μ₂ x ≤ twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x := by
    rw [twoClusterLimEnsemble_def, hx_ite, inv_eq_one_div, le_div_iff₀ hden_pos]
    exact (mul_le_mul_iff_right₀ hfM_pos).mp (by linarith [hcomb])
  refine ⟨hle_res, fun _ heq_res ↦ ?_⟩
  have hcomb_eq : (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 *
      (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹) = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by
    rw [twoClusterLimEnsemble_def, hx_ite] at heq_res
    have hmul1 : twoClusterLimMerged l₁ l₂ μ₁ μ₂ x * (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹) = 1 := by
      rw [heq_res, inv_mul_cancel₀ hden_pos.ne']
    calc (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹)
        = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x *
            (twoClusterLimMerged l₁ l₂ μ₁ μ₂ x * (l₁ * (x ⬝ᵥ u₁)⁻¹ + l₂ * (x ⬝ᵥ u₂)⁻¹)) := by ring
      _ = twoClusterLimMerged l₁ l₂ μ₁ μ₂ x := by rw [hmul1, mul_one]
  have hterm1 : l₁ * ((twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u₁)⁻¹) =
      l₁ * (y ⬝ᵥ (A₁ *ᵥ y)) := by
    linarith [mul_le_mul_of_nonneg_left hle₁ hl₁.le, mul_le_mul_of_nonneg_left hle₂ hl₂.le]
  have hterm2 : l₂ * ((twoClusterLimMerged l₁ l₂ μ₁ μ₂ x) ^ 2 * (x ⬝ᵥ u₂)⁻¹) =
      l₂ * (y ⬝ᵥ (A₂ *ᵥ y)) := by
    linarith [mul_le_mul_of_nonneg_left hle₁ hl₁.le, mul_le_mul_of_nonneg_left hle₂ hl₂.le]
  have hu₁_eq := heq₁ ((mul_left_cancel₀ hl₁.ne') hterm1)
  have hu₂_eq := heq₂ ((mul_left_cancel₀ hl₂.ne') hterm2)
  refine ⟨y ⬝ᵥ (A₁ *ᵥ y), y ⬝ᵥ (A₂ *ᵥ y), hb₁_pos, hb₂_pos, ?_⟩
  dsimp only [u₁, u₂]
  rw [hu₁_eq, hu₂_eq, smul_smul, smul_smul, mul_div_cancel₀ _ hb₁_pos.ne',
    mul_div_cancel₀ _ hb₂_pos.ne']

lemma twoClusterLimMerged_le_twoClusterLimEnsemble {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hl_sum : l₁ + l₂ = 1) (μ₁ μ₂ x : Fin p → ℝ) :
    twoClusterLimMerged l₁ l₂ μ₁ μ₂ x ≤ twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x :=
  (twoClusterLimMerged_le_and_strict_cond hl₁ hl₂ hl_sum μ₁ μ₂ x).1

lemma twoClusterLimMerged_lt_twoClusterLimEnsemble_at_sum {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hl_sum : l₁ + l₂ = 1) {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂) :
    twoClusterLimMerged l₁ l₂ μ₁ μ₂ (μ₁ + μ₂) <
      twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ (μ₁ + μ₂) := by
  have hx0 : μ₁ + μ₂ ≠ 0 := fun h ↦ hne_neg (eq_neg_of_add_eq_zero_left h)
  obtain ⟨hle, hcond⟩ := twoClusterLimMerged_le_and_strict_cond hl₁ hl₂ hl_sum μ₁ μ₂ (μ₁ + μ₂)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨c₁, c₂, hc₁, hc₂, hpar⟩ := hcond hx0 heq
  set c : ℝ := μ₁ ⬝ᵥ μ₂
  have hc2 : c ^ 2 < 1 := by
    have hδ := twoCluster_delta_pos (l₁ := 1 / 2) (l₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hμ₁ hμ₂ hne hne_neg
    have _h1c : 0 < 1 - c ^ 2 := by nlinarith
    linarith
  have hA₁ : (1 + Matrix.vecMulVec μ₁ μ₁) *ᵥ (((1 - c) / 2) • μ₁ + μ₂) = μ₁ + μ₂ := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct]
    have hsum : (∑ i : Fin p, μ₁ j * μ₁ i * (((1 - c) / 2) * μ₁ i + μ₂ i)) =
        μ₁ j * (((1 - c) / 2) * (μ₁ ⬝ᵥ μ₁) + (μ₁ ⬝ᵥ μ₂)) := by
      simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
    rw [hsum, hμ₁]
    dsimp only [c]
    ring
  have hA₂ : (1 + Matrix.vecMulVec μ₂ μ₂) *ᵥ (μ₁ + ((1 - c) / 2) • μ₂) = μ₁ + μ₂ := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct]
    have hsum : (∑ i : Fin p, μ₂ j * μ₂ i * (μ₁ i + ((1 - c) / 2) * μ₂ i)) =
        μ₂ j * ((μ₂ ⬝ᵥ μ₁) + ((1 - c) / 2) * (μ₂ ⬝ᵥ μ₂)) := by
      simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
    rw [hsum, hμ₂, dotProduct_comm μ₂ μ₁]
    dsimp only [c]
    ring
  have hu₁ : (1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ (μ₁ + μ₂) = ((1 - c) / 2) • μ₁ + μ₂ := by
    have hunit := isUnit_iff_ne_zero.mpr (posDef_one_add_vecMulVec μ₁).det_pos.ne'
    rw [← hA₁, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hu₂ : (1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ (μ₁ + μ₂) = μ₁ + ((1 - c) / 2) • μ₂ := by
    have hunit := isUnit_iff_ne_zero.mpr (posDef_one_add_vecMulVec μ₂).det_pos.ne'
    rw [← hA₂, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hu₁, hu₂] at hpar
  have hcomb0 : (c₁ * ((1 - c) / 2) - c₂) • μ₁ + (c₁ - c₂ * ((1 - c) / 2)) • μ₂ = 0 := by
    ext j
    have hj := congrFun hpar j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linarith
  set α : ℝ := c₁ * ((1 - c) / 2) - c₂
  set β : ℝ := c₁ - c₂ * ((1 - c) / 2)
  have hzero_norm : (α • μ₁ + β • μ₂) ⬝ᵥ (α • μ₁ + β • μ₂) = 0 := by
    rw [hcomb0, zero_dotProduct]
  have hnorm_exp : (α • μ₁ + β • μ₂) ⬝ᵥ (α • μ₁ + β • μ₂) =
      (α + c * β) ^ 2 + (1 - c ^ 2) * β ^ 2 := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hμ₁, hμ₂, dotProduct_comm μ₂ μ₁]
    dsimp only [c]
    ring
  rw [hnorm_exp] at hzero_norm
  have h1c : 0 < 1 - c ^ 2 := sub_pos.mpr hc2
  have hβ0 : β = 0 := by
    by_contra h
    have := mul_pos h1c (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg (α + c * β)]
  have hα0 : α = 0 := by
    by_contra h
    rw [hβ0] at hzero_norm
    nlinarith [sq_pos_of_ne_zero h]
  have hc1_eq : c₁ = c₂ * ((1 - c) / 2) := sub_eq_zero.mp hβ0
  have hc2_eq : c₂ = c₁ * ((1 - c) / 2) := (sub_eq_zero.mp hα0).symm
  have hsq_eq : c₁ * (1 - ((1 - c) / 2) ^ 2) = 0 := by
    calc c₁ * (1 - ((1 - c) / 2) ^ 2) = c₁ - (c₁ * ((1 - c) / 2)) * ((1 - c) / 2) := by ring
      _ = c₁ - c₂ * ((1 - c) / 2) := by rw [← hc2_eq]
      _ = 0 := sub_eq_zero.mpr hc1_eq
  have habs : |c| < 1 := abs_lt.mpr ⟨by nlinarith [hc2], by nlinarith [hc2]⟩
  have hpos_fac : 0 < 1 - ((1 - c) / 2) ^ 2 := by
    have hc_bnd := abs_lt.mp habs
    have _hlo : -1 < (1 - c) / 2 := by linarith [hc_bnd.1]
    have _hhi : (1 - c) / 2 < 1 := by linarith [hc_bnd.2]
    nlinarith
  rcases mul_eq_zero.mp hsq_eq with h0 | h0
  · exact hc₁.ne' h0
  · exact hpos_fac.ne' h0

/-- **Theorem 2(b) (`main.tex:249--258` under `E_{x_*}`)**: for `2 ≤ p`,
unit vectors `μ₁ ≠ ±μ₂`, `0 < l₁ < 1`, `l₂ = 1 - l₁`, and `x_* ~ N(0, I_p)`,
`E[lim (n * mergedCondVar)] < E[lim (n * ensembleOptCondVar)]` (and ratio `< 1`). -/
theorem theorem2_exStar_strict_lt {p : ℕ} (hp : 2 ≤ p) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁)
    (hl₁_lt : l₁ < 1) (hl₂ : l₂ = 1 - l₁) {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂) :
    let ν : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    0 < ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν ∧
      ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν <
        ∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar ∂ν ∧
      (∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν) /
        (∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar ∂ν) < 1 := by
  let ν : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hl₂_pos : 0 < l₂ := by linarith
  have hl_sum : l₁ + l₂ = 1 := by linarith
  have hAM : (1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂).PosDef :=
    twoCluster_AM_posDef hl₁.le hl₂_pos.le μ₁ μ₂
  have hA₁ : (1 + Matrix.vecMulVec μ₁ μ₁).PosDef := posDef_one_add_vecMulVec μ₁
  have hA₂ : (1 + Matrix.vecMulVec μ₂ μ₂).PosDef := posDef_one_add_vecMulVec μ₂
  have hp_pos : 0 < p := by omega
  have hfM_eq : ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν =
      (1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂)⁻¹.trace :=
    integral_quadForm_pi_gaussianReal_eq_trace _
  have hfM_pos : 0 < ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν := by
    rw [hfM_eq]
    exact posDef_trace_pos hp_pos hAM.inv
  have hfM_int : Integrable (twoClusterLimMerged l₁ l₂ μ₁ μ₂) ν := by
    change Integrable (fun xStar ↦ twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar) ν
    simp_rw [twoClusterLimMerged_def]
    simpa only [gaussianProd_def, Pi.zero_apply] using
      integrable_quadForm_gaussianProd
        (1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂)⁻¹
  let g : (Fin p → ℝ) → ℝ := fun x ↦ l₁⁻¹ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))
  have hg_int : Integrable g ν := by
    simpa only [g, gaussianProd_def, Pi.zero_apply] using
      (integrable_quadForm_gaussianProd (1 + Matrix.vecMulVec μ₁ μ₁)⁻¹).const_mul l₁⁻¹
  have hfE_meas : Measurable (twoClusterLimEnsemble l₁ l₂ μ₁ μ₂) := by
    classical
    have hq₁ : Measurable (fun x : Fin p → ℝ ↦
        (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹) :=
      (continuous_quadForm _).measurable.inv
    have hq₂ : Measurable (fun x : Fin p → ℝ ↦
        (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹) :=
      (continuous_quadForm _).measurable.inv
    have hinv_m : Measurable (fun x : Fin p → ℝ ↦
        (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
          l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹) :=
      ((hq₁.const_mul l₁).add (hq₂.const_mul l₂)).inv
    exact Measurable.ite (measurableSet_singleton (0 : Fin p → ℝ)) measurable_const hinv_m
  have hfE_bound : ∀ x : Fin p → ℝ, ‖twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x‖ ≤ ‖g x‖ := by
    intro x
    classical
    by_cases hx : x = 0
    · simp [twoClusterLimEnsemble_def, g, hx]
    · have ha₁ : 0 < x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x) := quadForm_inv_pos hA₁ hx
      have ha₂ : 0 < x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x) := quadForm_inv_pos hA₂ hx
      have hden : l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ ≤
          l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
          l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹ :=
        le_add_of_nonneg_right (mul_nonneg hl₂_pos.le (inv_nonneg.mpr ha₂.le))
      have hx_ite : (if x = 0 then (0 : ℝ)
            else (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
              l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹) =
          (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
            l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hx
      have hfE_le : twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x ≤ g x := by
        rw [twoClusterLimEnsemble_def, hx_ite]
        have h1 : (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹)⁻¹ = g x := by
          dsimp only [g]
          rw [mul_inv, inv_inv]
        rw [← h1]
        exact inv_anti₀ (mul_pos hl₁ (inv_pos.mpr ha₁)) hden
      have hfE_nn : 0 ≤ twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x := by
        rw [twoClusterLimEnsemble_def, hx_ite]
        positivity
      have hg_nn : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr hl₁.le) ha₁.le
      simpa [Real.norm_eq_abs, abs_of_nonneg hfE_nn, abs_of_nonneg hg_nn] using hfE_le
  have hfE_int : Integrable (twoClusterLimEnsemble l₁ l₂ μ₁ μ₂) ν :=
    hg_int.mono hfE_meas.aestronglyMeasurable (.of_forall hfE_bound)
  let h : (Fin p → ℝ) → ℝ := fun x ↦
    twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ x - twoClusterLimMerged l₁ l₂ μ₁ μ₂ x
  have hh_int : Integrable h ν := hfE_int.sub hfM_int
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    sub_nonneg.mpr (twoClusterLimMerged_le_twoClusterLimEnsemble hl₁ hl₂_pos hl_sum μ₁ μ₂ x)
  let x₀ : Fin p → ℝ := μ₁ + μ₂
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hne_neg (eq_neg_of_add_eq_zero_left h0)
  have hh_x₀_pos : 0 < h x₀ :=
    sub_pos.mpr (twoClusterLimMerged_lt_twoClusterLimEnsemble_at_sum hl₁ hl₂_pos hl_sum hμ₁ hμ₂
      hne hne_neg)
  let φ : (Fin p → ℝ) → ℝ := fun x ↦
    (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
      l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹ -
    twoClusterLimMerged l₁ l₂ μ₁ μ₂ x
  have hφ_cont : ContinuousAt φ x₀ := by
    have ha₁_pos : 0 < x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x₀) :=
      quadForm_inv_pos hA₁ hx₀_ne
    have ha₂_pos : 0 < x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x₀) :=
      quadForm_inv_pos hA₂ hx₀_ne
    have hsum_pos : 0 < l₁ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x₀))⁻¹ +
        l₂ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x₀))⁻¹ :=
      add_pos (mul_pos hl₁ (inv_pos.mpr ha₁_pos)) (mul_pos hl₂_pos (inv_pos.mpr ha₂_pos))
    have hnum_cont : ContinuousAt (fun x ↦
        l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
          l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹) x₀ :=
      (continuousAt_const.mul ((continuous_quadForm _).continuousAt.inv₀ ha₁_pos.ne')).add
        (continuousAt_const.mul ((continuous_quadForm _).continuousAt.inv₀ ha₂_pos.ne'))
    exact (hnum_cont.inv₀ hsum_pos.ne').sub (continuous_quadForm _).continuousAt
  have hx₀_ite : (if x₀ = 0 then (0 : ℝ)
        else (l₁ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x₀))⁻¹ +
          l₂ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x₀))⁻¹)⁻¹) =
      (l₁ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x₀))⁻¹ +
        l₂ * (x₀ ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x₀))⁻¹)⁻¹ :=
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx₀_ne
  have hφ_x₀ : φ x₀ = h x₀ := by
    classical
    simp [φ, h, twoClusterLimEnsemble_def, hx₀_ite]
  have hU_nhds : {x : Fin p → ℝ | x ≠ 0 ∧ h x₀ / 2 < φ x} ∈ 𝓝 x₀ :=
    Filter.inter_mem (isOpen_ne.mem_nhds hx₀_ne)
      (hφ_cont.eventually (Ioi_mem_nhds (by linarith [hφ_x₀])))
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp hU_nhds
  have hU_pos_meas : 0 < ν.real U := by
    have _ : Measure.IsOpenPosMeasure ν := isOpenPosMeasure_pi_gaussianReal p
    have hpos : 0 < ν U := hU_open.measure_pos ν ⟨x₀, hx₀_U⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top ν U)
  have hh_int_pos : 0 < ∫ x, h x ∂ν := by
    have hmono1 : (h x₀ / 2) * ν.real U ≤ ∫ x in U, h x ∂ν := by
      have hc_eq : ∫ _ in U, (h x₀ / 2) ∂ν = (h x₀ / 2) * ν.real U := by
        rw [setIntegral_const]
        simp [smul_eq_mul, mul_comm]
      rw [← hc_eq]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν U))
        hh_int.integrableOn hU_open.measurableSet fun x hxU ↦ ?_
      obtain ⟨hne0, hgt⟩ := hU_sub hxU
      classical
      have hx_ite : (if x = 0 then (0 : ℝ)
            else (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
              l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹) =
          (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
            l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹ :=
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0
      have heq_hx : h x = φ x := by simp [h, φ, twoClusterLimEnsemble_def, hx_ite]
      linarith
    have hmono2 : ∫ x in U, h x ∂ν ≤ ∫ x, h x ∂ν :=
      setIntegral_le_integral hh_int (.of_forall hh_nn)
    have hmul_pos : 0 < (h x₀ / 2) * ν.real U := mul_pos (half_pos hh_x₀_pos) hU_pos_meas
    linarith
  have hlt : ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν <
      ∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar ∂ν := by
    have hsub_eq : ∫ x, h x ∂ν =
        ∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar ∂ν -
          ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar ∂ν :=
      integral_sub hfE_int hfM_int
    linarith
  have hfE_pos : 0 < ∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar ∂ν :=
    lt_trans hfM_pos hlt
  exact ⟨hfM_pos, hlt, (div_lt_one hfE_pos).mpr hlt⟩

/-- Pushforward of `theorem2_exStar_strict_lt` to
`multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1`. -/
theorem theorem2_exStar_strict_lt_multivariateGaussian {p : ℕ} (hp : 2 ≤ p) {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₁_lt : l₁ < 1) (hl₂ : l₂ = 1 - l₁) {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hne : μ₁ ≠ μ₂) (hne_neg : μ₁ ≠ -μ₂) :
    let γ : Measure (EuclideanSpace ℝ (Fin p)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1
    ∫ xStar, twoClusterLimMerged l₁ l₂ μ₁ μ₂ xStar.ofLp ∂γ <
      ∫ xStar, twoClusterLimEnsemble l₁ l₂ μ₁ μ₂ xStar.ofLp ∂γ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin p)) = WithLp.toLp 2 (0 : Fin p → ℝ) := rfl
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
      (1 : Matrix (Fin p) (Fin p) ℝ)).map WithLp.ofLp =
      Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
    rw [h0]
    simpa only [Pi.zero_apply] using multivariateGaussian_one_map_ofLp (0 : Fin p → ℝ)
  have hm_meas : AEStronglyMeasurable (twoClusterLimMerged l₁ l₂ μ₁ μ₂)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1).map WithLp.ofLp) :=
    (continuous_quadForm _).aestronglyMeasurable
  have he_meas : AEStronglyMeasurable (twoClusterLimEnsemble l₁ l₂ μ₁ μ₂)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1).map WithLp.ofLp) := by
    classical
    have hq₁ : Measurable (fun x : Fin p → ℝ ↦
        (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹) :=
      (continuous_quadForm _).measurable.inv
    have hq₂ : Measurable (fun x : Fin p → ℝ ↦
        (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹) :=
      (continuous_quadForm _).measurable.inv
    have hinv_m : Measurable (fun x : Fin p → ℝ ↦
        (l₁ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹ *ᵥ x))⁻¹ +
          l₂ * (x ⬝ᵥ ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹ *ᵥ x))⁻¹)⁻¹) :=
      ((hq₁.const_mul l₁).add (hq₂.const_mul l₂)).inv
    exact (Measurable.ite (measurableSet_singleton (0 : Fin p → ℝ)) measurable_const
      hinv_m).aestronglyMeasurable
  have hpi := (theorem2_exStar_strict_lt hp hl₁ hl₁_lt hl₂ hμ₁ hμ₂ hne hne_neg).2.1
  rw [← hlaw, integral_map (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hm_meas,
    integral_map (PiLp.continuous_ofLp 2 _).measurable.aemeasurable he_meas] at hpi
  exact hpi

private lemma gaussianSample_matrix_hasLaw_and_indep {p : ℕ} (μ : Fin 2 → Fin p → ℝ) :
    let Ω := GaussianSampleSpace 2 p
    let P : Measure Ω := gaussianSampleMeasure μ
    let X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin p) ℝ :=
      fun _ t ω ↦ Matrix.of fun i j ↦ ω.1 (i : ℕ) t j
    (∀ N t i, HasLaw (fun ω ↦ X N t ω i)
      (Measure.pi fun j : Fin p ↦ gaussianReal (μ t j) 1) P) ∧
    (∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
      IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P) ∧
    (∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) := by
  intro Ω P X
  refine ⟨fun N t i ↦ ?_, fun N ↦ gaussianSample_row_pairwise_indep_joint μ N,
    fun N t ↦ gaussianSample_row_pairwise_indep μ (fun _ _ ↦ N + 1) N t⟩
  have h : HasLaw (fun ω ↦ X N t ω i) (gaussianProd p (μ t)) P :=
    gaussianSample_row_hasLaw μ (i : ℕ) t
  rwa [gaussianProd_def] at h

/-- **Counterexample 1 to Theorem 2 (`main.tex:249--258`) without
`E_{x_*}`**: for `p = 2`, `μ₁ = ![1, 0]`, `μ₂ = ![0, 1]`, `l₁ = l₂ = 1/2`, with independent
`N(μ_t, I_2)` rows and independent `x_* ~ N(0, I_2)`, the un-averaged conditional variance ratio
`mergedCondVar / ensembleOptCondVar` fails to converge in probability to any deterministic `κ : ℝ`
(its limit is `1` at `![1, 0]` and `8/9` at `![1, 1]`). -/
theorem theorem2_conditional_xStar_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ)
      (xStar : Ω → Fin 2 → ℝ),
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i)
        (Measure.pi fun j : Fin 2 ↦ gaussianReal (![![1, 0], ![0, 1]] t j) 1) P) ∧
      (∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
        IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P) ∧
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) ∧
      HasLaw xStar (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P ∧
      IndepFun xStar (fun ω N t ↦ X N t ω) P ∧
      (∀ κ : ℝ, ¬ TendstoInMeasure P
        (fun N ω ↦ mergedCondVar (X N · ω) (xStar ω) / ensembleOptCondVar (X N · ω) (xStar ω))
        atTop (fun _ ↦ κ)) := by
  let μ₁ : Fin 2 → ℝ := ![1, 0]
  let μ₂ : Fin 2 → ℝ := ![0, 1]
  let μ : Fin 2 → Fin 2 → ℝ := ![μ₁, μ₂]
  let Ω := GaussianSampleSpace 2 2
  let P : Measure Ω := gaussianSampleMeasure μ
  let X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ :=
    fun N t ω ↦ Matrix.of fun i j ↦ ω.1 (i : ℕ) t j
  let xStar : Ω → Fin 2 → ℝ := fun ω ↦ ω.2
  obtain ⟨hlaw, hindep_joint, hindep⟩ := gaussianSample_matrix_hasLaw_and_indep μ
  have hx_law : HasLaw xStar (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P := by
    have h : HasLaw xStar (gaussianProd 2 0) P := gaussianSample_xStar_hasLaw μ
    rw [gaussianProd_def] at h
    simpa only [Pi.zero_apply] using h
  have hx_indep : IndepFun xStar (fun ω N t ↦ X N t ω) P := by
    have hF : Measurable (fun (f : ℕ → Fin 2 → Fin 2 → ℝ) (N : ℕ) (t : Fin 2) ↦
        Matrix.of fun (i : Fin (N + 1)) (j : Fin 2) ↦ f (i : ℕ) t j) := by
      refine measurable_pi_iff.mpr fun N ↦ measurable_pi_iff.mpr fun t ↦
        Matrix.measurable_iff.mpr fun i j ↦ ?_
      have h1 : Measurable (fun f : ℕ → Fin 2 → Fin 2 → ℝ ↦ f (i : ℕ)) :=
        measurable_pi_apply (i : ℕ)
      have h2 : Measurable (fun g : Fin 2 → Fin 2 → ℝ ↦ g t) := measurable_pi_apply t
      have h3 : Measurable (fun v : Fin 2 → ℝ ↦ v j) := measurable_pi_apply j
      exact (h3.comp h2).comp h1
    exact (gaussianSample_xStar_indep μ).comp measurable_id hF
  have hm_tend : ∀ t : Fin 2, Tendsto (fun N : ℕ ↦ (fun N' (_ : Fin 2) ↦ N' + 1) N t) atTop atTop :=
    fun _ ↦ tendsto_add_atTop_nat 1
  have hgram_prob : ∀ q : Fin 2 × Fin 2 × Fin 2,
      TendstoInMeasure P
        (fun (N : ℕ) ω ↦ (((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N q.1 ω)) q.2.1 q.2.2)
        atTop (fun _ ↦ (1 + Matrix.vecMulVec (μ q.1) (μ q.1)) q.2.1 q.2.2) := fun q ↦ by
    have h := tendstoInMeasure_inv_smul_gramMatrix_entry (m := fun N _ ↦ N + 1) hm_tend
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).1 j)
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).2.1 j)
      (fun t j k ↦ (pi_gaussianReal_mean_cov (μ t)).2.2 j k) hlaw hindep q.1 q.2.1 q.2.2
    simpa [P, X] using h
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec μ₁ μ₁
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec μ₂ μ₂
  let AM : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 2 : ℝ) • Matrix.vecMulVec μ₁ μ₁ +
    (1 / 2 : ℝ) • Matrix.vecMulVec μ₂ μ₂
  have hA₁_pd : A₁.PosDef := posDef_one_add_vecMulVec μ₁
  have hA₂_pd : A₂.PosDef := posDef_one_add_vecMulVec μ₂
  have hAM_pd : AM.PosDef := twoCluster_AM_posDef (by norm_num) (by norm_num) μ₁ μ₂
  let mat : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y t ↦ Matrix.of fun j k ↦ y (t, j, k)
  let g : (Fin 2 × Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun y x ↦
    let G0 := mat y 0
    let G1 := mat y 1
    let GM := (1 / 2 : ℝ) • G0 + (1 / 2 : ℝ) • G1
    (x ⬝ᵥ (GM⁻¹ *ᵥ x)) / ((1 / 2 : ℝ) * (x ⬝ᵥ (G0⁻¹ *ᵥ x))⁻¹ +
      (1 / 2 : ℝ) * (x ⬝ᵥ (G1⁻¹ *ᵥ x))⁻¹)⁻¹
  let y₀ : Fin 2 × Fin 2 × Fin 2 → ℝ :=
    fun q ↦ (1 + Matrix.vecMulVec (μ q.1) (μ q.1)) q.2.1 q.2.2
  have hmat0 : mat y₀ 0 = A₁ := by ext j k; rfl
  have hmat1 : mat y₀ 1 = A₂ := by ext j k; rfl
  have hmatM : (1 / 2 : ℝ) • mat y₀ 0 + (1 / 2 : ℝ) • mat y₀ 1 = AM := by
    rw [hmat0, hmat1]
    ext j k
    simp only [A₁, A₂, AM, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hx_ne0_ae : ∀ᵐ ω ∂P, xStar ω ≠ 0 := by
    have hzero : P {ω | xStar ω = 0} = 0 := by
      rw [show {ω | xStar ω = 0} = xStar ⁻¹' {(0 : Fin 2 → ℝ)} from rfl,
        ← Measure.map_apply measurable_snd (measurableSet_singleton 0), hx_law.map_eq]
      have hset : {(0 : Fin 2 → ℝ)} = Set.univ.pi fun _ : Fin 2 ↦ ({0} : Set ℝ) := by
        ext x
        simp [funext_iff]
      rw [hset, Measure.pi_pi]
      have hg0 : gaussianReal (0 : ℝ) 1 {0} = 0 := by
        rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero {0},
          Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
      simp only [hg0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    exact ae_iff.mpr (by simpa using hzero)
  have hmat_cont : ∀ t : Fin 2, Continuous (fun y : Fin 2 × Fin 2 × Fin 2 → ℝ ↦ mat y t) :=
    fun t ↦ continuous_matrix fun j k ↦ continuous_apply (t, j, k)
  have hg_cont_at : ∀ x : Fin 2 → ℝ, x ≠ 0 → ContinuousAt (fun y ↦ g y x) y₀ := fun x hx ↦ by
    have ha₁ : 0 < x ⬝ᵥ (A₁⁻¹ *ᵥ x) := quadForm_inv_pos hA₁_pd hx
    have ha₂ : 0 < x ⬝ᵥ (A₂⁻¹ *ᵥ x) := quadForm_inv_pos hA₂_pd hx
    have hden_pos : 0 < (1 / 2 : ℝ) * (x ⬝ᵥ (A₁⁻¹ *ᵥ x))⁻¹ +
        (1 / 2 : ℝ) * (x ⬝ᵥ (A₂⁻¹ *ᵥ x))⁻¹ := by positivity
    have hinv_tend0 : Tendsto (fun y ↦ (mat y 0)⁻¹) (𝓝 y₀) (𝓝 A₁⁻¹) :=
      hA₁_pd.tendsto_inv (by rw [← hmat0]; exact (hmat_cont 0).continuousAt)
    have hinv_tend1 : Tendsto (fun y ↦ (mat y 1)⁻¹) (𝓝 y₀) (𝓝 A₂⁻¹) :=
      hA₂_pd.tendsto_inv (by rw [← hmat1]; exact (hmat_cont 1).continuousAt)
    have hinv_tendM : Tendsto (fun y ↦ ((1 / 2 : ℝ) • mat y 0 + (1 / 2 : ℝ) • mat y 1)⁻¹)
        (𝓝 y₀) (𝓝 AM⁻¹) := by
      refine hAM_pd.tendsto_inv ?_
      rw [← hmatM]
      exact (((hmat_cont 0).const_smul (1 / 2 : ℝ)).add
        ((hmat_cont 1).const_smul (1 / 2 : ℝ))).continuousAt
    have hquad_cont : ∀ (M₀ : Matrix (Fin 2) (Fin 2) ℝ)
        {F : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ},
        Tendsto F (𝓝 y₀) (𝓝 M₀) →
        Tendsto (fun y ↦ x ⬝ᵥ (F y *ᵥ x)) (𝓝 y₀) (𝓝 (x ⬝ᵥ (M₀ *ᵥ x))) := fun M₀ F hF ↦ by
      have hq : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact (hq.continuousAt.tendsto).comp hF
    have ht_num := hquad_cont AM⁻¹ hinv_tendM
    have ht_a1 := hquad_cont A₁⁻¹ hinv_tend0
    have ht_a2 := hquad_cont A₂⁻¹ hinv_tend1
    have ht_den :=
      ((tendsto_const_nhds.mul (ht_a1.inv₀ ha₁.ne')).add
        (tendsto_const_nhds.mul (ht_a2.inv₀ ha₂.ne'))).inv₀ hden_pos.ne'
    have hden_ne : ((1 / 2 : ℝ) * (x ⬝ᵥ (A₁⁻¹ *ᵥ x))⁻¹ +
        (1 / 2 : ℝ) * (x ⬝ᵥ (A₂⁻¹ *ᵥ x))⁻¹)⁻¹ ≠ 0 := (inv_pos.mpr hden_pos).ne'
    have ht_div : Tendsto (fun y ↦
        (x ⬝ᵥ (((1 / 2 : ℝ) • mat y 0 + (1 / 2 : ℝ) • mat y 1)⁻¹ *ᵥ x)) /
          ((1 / 2 : ℝ) * (x ⬝ᵥ ((mat y 0)⁻¹ *ᵥ x))⁻¹ +
            (1 / 2 : ℝ) * (x ⬝ᵥ ((mat y 1)⁻¹ *ᵥ x))⁻¹)⁻¹)
        (𝓝 y₀) (𝓝 (x ⬝ᵥ (AM⁻¹ *ᵥ x) /
          ((1 / 2 : ℝ) * (x ⬝ᵥ (A₁⁻¹ *ᵥ x))⁻¹ +
            (1 / 2 : ℝ) * (x ⬝ᵥ (A₂⁻¹ *ᵥ x))⁻¹)⁻¹)) :=
      ht_num.div ht_den hden_ne
    have hAM_eq : (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ = AM := by rw [← hmatM, hmat0, hmat1]
    simpa only [ContinuousAt, g, hmat0, hmat1, hAM_eq] using ht_div
  have hg_cont : ∀ᵐ ω ∂P, ContinuousAt (fun y ↦ g y (xStar ω)) y₀ :=
    hx_ne0_ae.mono fun ω hω ↦ hg_cont_at (xStar ω) hω
  let Y : ℕ → Ω → Fin 2 × Fin 2 × Fin 2 → ℝ := fun (N : ℕ) ω q ↦
    (((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N q.1 ω)) q.2.1 q.2.2
  have hX_meas : ∀ N t, Measurable (fun ω ↦ X N t ω) := fun N t ↦
    Matrix.measurable_iff.mpr fun i j ↦ by
      dsimp only [X, Matrix.of_apply]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
        ((measurable_pi_apply (i : ℕ)).comp measurable_fst))
  have hcond_meas : ∀ (M : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      Measurable M → Measurable (fun ω ↦ xStar ω ⬝ᵥ ((M ω)⁻¹ *ᵥ xStar ω)) := by
    intro M hM
    have hinv_m : Measurable (fun ω ↦ (M ω)⁻¹) := TauCeti.measurable_matrix_inv.comp hM
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine ((measurable_pi_apply j).comp measurable_snd).mul ?_
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((Matrix.measurable_apply (i := j) (j := k)).comp hinv_m).mul
      ((measurable_pi_apply k).comp measurable_snd)
  have hg_meas : ∀ N, AEMeasurable (fun ω ↦ g (Y N ω) (xStar ω)) P := fun N ↦ by
    have hG : ∀ t : Fin 2, Measurable (fun ω ↦ mat (Y N ω) t) := fun t ↦ by
      have hgm : Measurable (fun ω ↦ ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) :=
        (measurable_gram.comp (hX_meas N t)).const_smul ((N : ℝ) + 1)⁻¹
      have heq : (fun ω ↦ mat (Y N ω) t) =
          fun ω ↦ ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω) := by
        ext ω j k
        rfl
      rwa [heq]
    have hGM : Measurable (fun ω ↦ (1 / 2 : ℝ) • mat (Y N ω) 0 + (1 / 2 : ℝ) • mat (Y N ω) 1) := by
      rw [Matrix.measurable_iff]
      intro j k
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((Matrix.measurable_apply (i := j) (j := k)).comp (hG 0)).const_mul _).add
        (((Matrix.measurable_apply (i := j) (j := k)).comp (hG 1)).const_mul _)
    exact ((hcond_meas _ hGM).div
      ((((hcond_meas _ (hG 0)).inv.const_mul _).add
        ((hcond_meas _ (hG 1)).inv.const_mul _)).inv)).aemeasurable
  have hlim_g := tendstoInMeasure_of_continuousAt_pi_with_rv hgram_prob hg_cont hg_meas
  have hratio_eq : ∀ N ω,
      mergedCondVar (X N · ω) (xStar ω) / ensembleOptCondVar (X N · ω) (xStar ω) =
        g (Y N ω) (xStar ω) := fun N ω ↦ by
    have hn_ne : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
    have hG0 : mat (Y N ω) 0 = ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N 0 ω) := by
      ext j k; rfl
    have hG1 : mat (Y N ω) 1 = ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N 1 ω) := by
      ext j k; rfl
    have hGM : (1 / 2 : ℝ) • mat (Y N ω) 0 + (1 / 2 : ℝ) • mat (Y N ω) 1 =
        (2 * ((N : ℝ) + 1))⁻¹ • ∑ t : Fin 2, ProbabilityTheory.gramMatrix (X N t ω) := by
      rw [hG0, hG1, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
      have hsc : (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹ = (2 * ((N : ℝ) + 1))⁻¹ := by
        rw [mul_inv, one_div]
      rw [hsc]
    have hnum : g (Y N ω) (xStar ω) =
        ((2 * ((N : ℝ) + 1)) * mergedCondVar (X N · ω) (xStar ω)) /
          ((2 * ((N : ℝ) + 1)) * ensembleOptCondVar (X N · ω) (xStar ω)) := by
      have hm_inv : (((N : ℝ) + 1)⁻¹)⁻¹ = (N : ℝ) + 1 := inv_inv _
      have h2m_inv : ((2 * ((N : ℝ) + 1))⁻¹)⁻¹ = 2 * ((N : ℝ) + 1) := inv_inv _
      dsimp only [g]
      rw [hGM, hG0, hG1, inv_real_smul_eq, inv_real_smul_eq, inv_real_smul_eq, hm_inv, h2m_inv,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        mergedCondVar_def, ensembleOptCondVar_def]
      simp only [Fin.sum_univ_two, clusterCondVar_def]
      congr 1
      set u₀ : ℝ := xStar ω ⬝ᵥ ((ProbabilityTheory.gramMatrix (X N 0 ω))⁻¹ *ᵥ xStar ω)
      set u₁ : ℝ := xStar ω ⬝ᵥ ((ProbabilityTheory.gramMatrix (X N 1 ω))⁻¹ *ᵥ xStar ω)
      have hfac : (1 / 2 : ℝ) * (((N : ℝ) + 1) * u₀)⁻¹ + (1 / 2 : ℝ) * (((N : ℝ) + 1) * u₁)⁻¹ =
          (2 * ((N : ℝ) + 1))⁻¹ * (u₀⁻¹ + u₁⁻¹) := by
        rw [mul_inv, mul_inv, mul_inv, one_div]
        ring
      rw [hfac, mul_inv, inv_inv]
    rw [hnum, mul_div_mul_left _ _ hn_ne]
  have hlim_ratio : TendstoInMeasure P
      (fun N ω ↦ mergedCondVar (X N · ω) (xStar ω) / ensembleOptCondVar (X N · ω) (xStar ω))
      atTop (fun ω ↦ g y₀ (xStar ω)) :=
    hlim_g.congr (fun N ↦ .of_forall fun ω ↦ (hratio_eq N ω).symm) EventuallyEq.rfl
  have hinv_mul : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M.PosDef → ∀ (v x : Fin 2 → ℝ),
      M *ᵥ v = x → M⁻¹ *ᵥ x = v := fun hM v x h ↦ by
    have hu := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hg_at_10 : g y₀ ![1, 0] = 1 := by
    have h0 : A₁ *ᵥ ![1 / 2, 0] = ![1, 0] := by
      ext j
      fin_cases j <;> simp [A₁, μ₁, Matrix.mulVec, dotProduct]
      norm_num
    have h1 : A₂ *ᵥ ![1, 0] = ![1, 0] := by
      ext j
      fin_cases j <;> simp [A₂, μ₂, Matrix.mulVec, dotProduct]
    have hM : AM *ᵥ ![2 / 3, 0] = ![1, 0] := by
      ext j
      fin_cases j <;> simp [AM, μ₁, μ₂, Matrix.mulVec, dotProduct]
      norm_num
    dsimp only [g]
    rw [hmatM, hmat0, hmat1, hinv_mul hA₁_pd _ _ h0, hinv_mul hA₂_pd _ _ h1,
      hinv_mul hAM_pd _ _ hM]
    simp [dotProduct]
    norm_num
  have hg_at_11 : g y₀ ![1, 1] = 8 / 9 := by
    have h0 : A₁ *ᵥ ![1 / 2, 1] = ![1, 1] := by
      ext j
      fin_cases j <;> simp [A₁, μ₁, Matrix.mulVec, dotProduct]
      norm_num
    have h1 : A₂ *ᵥ ![1, 1 / 2] = ![1, 1] := by
      ext j
      fin_cases j <;> simp [A₂, μ₂, Matrix.mulVec, dotProduct]
      norm_num
    have hM : AM *ᵥ ![2 / 3, 2 / 3] = ![1, 1] := by
      ext j
      fin_cases j <;> simp [AM, μ₁, μ₂, Matrix.mulVec, dotProduct] <;> norm_num
    dsimp only [g]
    rw [hmatM, hmat0, hmat1, hinv_mul hA₁_pd _ _ h0, hinv_mul hA₂_pd _ _ h1,
      hinv_mul hAM_pd _ _ hM]
    simp [dotProduct]
    norm_num
  have hgx_cont : ∀ x : Fin 2 → ℝ, x ≠ 0 → ContinuousAt (fun z ↦ g y₀ z) x := fun x hx ↦ by
    have ha₁ : 0 < x ⬝ᵥ (A₁⁻¹ *ᵥ x) := quadForm_inv_pos hA₁_pd hx
    have ha₂ : 0 < x ⬝ᵥ (A₂⁻¹ *ᵥ x) := quadForm_inv_pos hA₂_pd hx
    have hden_pos : 0 < (1 / 2 : ℝ) * (x ⬝ᵥ (A₁⁻¹ *ᵥ x))⁻¹ +
        (1 / 2 : ℝ) * (x ⬝ᵥ (A₂⁻¹ *ᵥ x))⁻¹ := by positivity
    dsimp only [g]
    rw [hmatM, hmat0, hmat1]
    have hnum_c : ContinuousAt (fun z : Fin 2 → ℝ ↦ z ⬝ᵥ (AM⁻¹ *ᵥ z)) x :=
      (continuous_quadForm AM⁻¹).continuousAt
    have hden_c : ContinuousAt (fun z : Fin 2 → ℝ ↦
        ((1 / 2 : ℝ) * (z ⬝ᵥ (A₁⁻¹ *ᵥ z))⁻¹ + (1 / 2 : ℝ) * (z ⬝ᵥ (A₂⁻¹ *ᵥ z))⁻¹)⁻¹) x :=
      ((continuousAt_const.mul ((continuous_quadForm A₁⁻¹).continuousAt.inv₀ ha₁.ne')).add
        (continuousAt_const.mul ((continuous_quadForm A₂⁻¹).continuousAt.inv₀ ha₂.ne'))).inv₀
        hden_pos.ne'
    exact hnum_c.div hden_c (inv_pos.mpr hden_pos).ne'
  refine ⟨Ω, inferInstance, P, inferInstance, X, xStar, hlaw, hindep_joint, hindep, hx_law,
    hx_indep, fun κ hκ ↦ ?_⟩
  have hae := tendstoInMeasure_ae_unique hlim_ratio hκ
  have hcontra : ∀ x : Fin 2 → ℝ, x ≠ 0 → g y₀ x = κ := fun x hx ↦ by
    by_contra hne
    let U : Set (Fin 2 → ℝ) := {z | |g y₀ z - κ| > |g y₀ x - κ| / 2}
    have hx_cont : ContinuousAt (fun z ↦ |g y₀ z - κ|) x :=
      ((hgx_cont x hx).sub continuousAt_const).abs
    have hU_nhds : U ∈ 𝓝 x :=
      hx_cont.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne))))
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
    have hpos : 0 < P.real {ω | xStar ω ∈ V} :=
      gaussianProd_open_pos_measure μ hV_open ⟨x, hxV⟩
    have hnull : P {ω | xStar ω ∈ V} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      intro heq
      have hgt := hVU hω
      dsimp only [U, Set.mem_ofPred_eq] at hgt
      dsimp only at heq
      rw [heq, sub_self, abs_zero] at hgt
      linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
    have h0 : P.real {ω | xStar ω ∈ V} = 0 := by rw [Measure.real, hnull, ENNReal.toReal_zero]
    linarith
  have h10_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have h11_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have h1 := hcontra ![1, 0] h10_ne
  have h2 := hcontra ![1, 1] h11_ne
  rw [hg_at_10] at h1
  rw [hg_at_11] at h2
  linarith

private lemma collinear_ratio_tendstoInMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (hp : 0 < p) {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl_sum : l₁ + l₂ = 1)
    (hn : Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop)
    (hprop₀ : Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁))
    (hprop₁ : Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂))
    {ν : Fin 2 → Measure (Fin p → ℝ)} {μ₁ μ₂ : Fin p → ℝ}
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = 1) (hμ₂ : μ₂ ⬝ᵥ μ₂ = 1) (hc_sq : (μ₁ ⬝ᵥ μ₂) ^ 2 = 1)
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 = (p : ℝ) - 1 / 2 ∧
      twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 = (p : ℝ) - 1 / 2 ∧
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ 1) := by
  have hs₂ : twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 = (p : ℝ) - 1 / 2 := by
    rw [twoClusterS2Repaired_unit_eq p hl₁.le hl₂.le hl_sum hμ₁ hμ₂, hc_sq]
    ring
  have hs₁ : twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 = (p : ℝ) - 1 / 2 :=
    twoClusterS1_unit_eq hp hl_sum hμ₁ hμ₂
  let l : Fin 2 → ℝ := ![l₁, l₂]
  have hl : ∀ t : Fin 2, 0 < l t := fun t ↦ by fin_cases t <;> assumption
  have hn' : Tendsto (fun N ↦ ∑ t : Fin 2, m N t) atTop atTop := by
    simpa only [Fin.sum_univ_two] using hn
  have hprop : ∀ t : Fin 2,
      Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin 2, (m N s : ℝ))) atTop (𝓝 (l t)) := fun t ↦ by
    fin_cases t
    · simpa [l, Fin.sum_univ_two] using hprop₀
    · simpa [l, Fin.sum_univ_two] using hprop₁
  have hm_lim := tendstoInMeasure_mul_mergedAvgCondVar hl hn' hprop hmem hmean hcov hlaw hindep
  have he_lim := tendstoInMeasure_mul_ensembleAvgCondVar (by decide : 0 < 2) hp hl hn' hprop
    hmem hmean hcov hlaw hindep
  have hme_eq : (1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace =
      (p : ℝ) - 1 / 2 := by
    have hsum : 1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) =
        1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂ := by
      simp only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    rw [hsum, twoCluster_merged_limit_eq_s2Repaired hl₁.le hl₂.le μ₁ μ₂, hs₂]
  have hee_eq :
      (∑ t : Fin 2, l t * ((1 + Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace)⁻¹)⁻¹ =
      (p : ℝ) - 1 / 2 := by
    have h := twoCluster_ensemble_limit_eq_s1 hp hl₁ hl₂ hl_sum μ₁ μ₂
    rw [hs₁] at h
    simpa only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  rw [hme_eq] at hm_lim
  rw [hee_eq] at he_lim
  have hp_half_pos : 0 < (p : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hdiv := tendstoInMeasure_div_const hp_half_pos.ne' hm_lim he_lim
    (fun N ↦ (aemeasurable_mergedAvgCondVar (hX_meas N)).const_mul _)
    (fun N ↦ (aemeasurable_ensembleAvgCondVar (hX_meas N)).const_mul _)
  rw [div_self hp_half_pos.ne'] at hdiv
  refine ⟨hs₂, hs₁, hdiv.congr' ((hn.eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun ω ↦ ?_)
    EventuallyEq.rfl⟩
  have hn_pos : (0 : ℝ) < ∑ t : Fin 2, (m N t : ℝ) := by
    simpa only [Fin.sum_univ_two, Nat.cast_add] using
      (by exact_mod_cast hN : (0 : ℝ) < (m N 0 + m N 1 : ℕ))
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- **Counterexample 2 to Theorem 2 (`main.tex:249--258`) for `p = 1`**:
in dimension `p = 1`, any two unit mean vectors satisfy `(μ₁ ⬝ᵥ μ₂)² = 1`, so the limiting
variance ratio is `1` rather than `< 1`. -/
theorem theorem2_dim_one_counterexample :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ},
      0 < l₁ → 0 < l₂ → l₁ + l₂ = 1 →
      Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop →
      Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁) →
      Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂) →
      ∀ {ν : Fin 2 → Measure (Fin 1 → ℝ)} {μ₁ μ₂ : Fin 1 → ℝ},
      μ₁ ⬝ᵥ μ₁ = 1 → μ₂ ⬝ᵥ μ₂ = 1 →
      (∀ t j, MemLp (fun x : Fin 1 → ℝ ↦ x j) 2 (ν t)) →
      (∀ t j, ∫ x : Fin 1 → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j) →
      (∀ t j k, cov[fun x : Fin 1 → ℝ ↦ x j, fun x : Fin 1 → ℝ ↦ x k; ν t] =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) j k) →
      ∀ {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin 1) ℝ},
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P) →
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) →
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ₁ μ₂ : Fin 1 → ℝ)
      (X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 1) ℝ),
      μ₁ ⬝ᵥ μ₁ = 1 ∧ μ₂ ⬝ᵥ μ₂ = 1 ∧
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i)
        (Measure.pi fun j : Fin 1 ↦ gaussianReal (![μ₁, μ₂] t j) 1) P) ∧
      (∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
        IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P) ∧
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) ∧
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ 1) ∧
      ∀ κ : ℝ, κ < 1 → ¬ TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ κ)) := by
  refine ⟨fun {Ω _ P _ m l₁ l₂} hl₁ hl₂ hl_sum hn hprop₀ hprop₁ {ν μ₁ μ₂} hμ₁ hμ₂ hmem hmean
      hcov {X} hlaw hindep ↦ ?_, ?_⟩
  · have hc_sq : (μ₁ ⬝ᵥ μ₂) ^ 2 = 1 := by
      have h1 : μ₁ 0 ^ 2 = 1 := by simpa [dotProduct, sq] using hμ₁
      have h2 : μ₂ 0 ^ 2 = 1 := by simpa [dotProduct, sq] using hμ₂
      have hc : (μ₁ ⬝ᵥ μ₂) ^ 2 = μ₁ 0 ^ 2 * μ₂ 0 ^ 2 := by
        simp [dotProduct]
        ring
      rw [hc, h1, h2, mul_one]
    exact (collinear_ratio_tendstoInMeasure_one one_pos hl₁ hl₂ hl_sum hn hprop₀ hprop₁
      hμ₁ hμ₂ hc_sq hmem hmean hcov hlaw hindep).2.2
  · let μ₁ : Fin 1 → ℝ := ![1]
    let μ₂ : Fin 1 → ℝ := ![-1]
    let μ : Fin 2 → Fin 1 → ℝ := ![μ₁, μ₂]
    let Ω := GaussianSampleSpace 2 1
    let P : Measure Ω := gaussianSampleMeasure μ
    let X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 1) ℝ :=
      fun N t ω ↦ Matrix.of fun i j ↦ ω.1 (i : ℕ) t j
    obtain ⟨hlaw, hindep_joint, hindep⟩ := gaussianSample_matrix_hasLaw_and_indep μ
    have hμ₁ : μ₁ ⬝ᵥ μ₁ = 1 := by simp [μ₁, dotProduct]
    have hμ₂ : μ₂ ⬝ᵥ μ₂ = 1 := by simp [μ₂, dotProduct]
    have hc_sq : (μ₁ ⬝ᵥ μ₂) ^ 2 = 1 := by simp [μ₁, μ₂, dotProduct]
    have hn : Tendsto (fun N : ℕ ↦ (N + 1) + (N + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
    have hprop :
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have heq :
          (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ))) =
          fun _ ↦ (1 / 2 : ℝ) := by
        ext N
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        field_simp [hpos.ne']
        ring
      rw [heq]
      exact tendsto_const_nhds
    have hlim := (collinear_ratio_tendstoInMeasure_one one_pos (m := fun N _ ↦ N + 1)
      (l₁ := 1 / 2) (l₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hn hprop hprop
      (ν := fun t ↦ Measure.pi fun j : Fin 1 ↦ gaussianReal (μ t j) 1)
      (μ₁ := μ₁) (μ₂ := μ₂) hμ₁ hμ₂ hc_sq
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).1 j)
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).2.1 j)
      (fun t j k ↦ (pi_gaussianReal_mean_cov (μ t)).2.2 j k)
      hlaw hindep).2.2
    refine ⟨Ω, inferInstance, P, inferInstance, μ₁, μ₂, X,
      hμ₁, hμ₂, hlaw, hindep_joint, hindep, hlim, fun κ hκ hlim_κ ↦ ?_⟩
    have hae := tendstoInMeasure_ae_unique hlim hlim_κ
    have h0 : P (Set.ofPred fun _ : Ω ↦ ¬ (1 : ℝ) = κ) = 0 := ae_iff.mp hae
    have huniv : (Set.ofPred fun _ : Ω ↦ ¬ (1 : ℝ) = κ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ ne_of_gt hκ
    rw [huniv, (instIsProbGaussianSampleMeasure μ).measure_univ] at h0
    exact one_ne_zero h0

/-- **Counterexample 3 to Theorem 2 (`main.tex:249--258`) for collinear
means**: in any dimension `2 ≤ p`, if `μ₂ = μ₁` or `μ₂ = -μ₁` (unit vectors), then `δ = 0` and
the limiting variance ratio equals `1` rather than `< 1`. -/
theorem theorem2_collinear_counterexample :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {p : ℕ}, 2 ≤ p →
      ∀ {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ},
      0 < l₁ → 0 < l₂ → l₁ + l₂ = 1 →
      Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop →
      Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁) →
      Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂) →
      ∀ {ν : Fin 2 → Measure (Fin p → ℝ)} {μ₁ μ₂ : Fin p → ℝ},
      μ₁ ⬝ᵥ μ₁ = 1 → μ₂ ⬝ᵥ μ₂ = 1 → (μ₂ = μ₁ ∨ μ₂ = -μ₁) →
      (∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t)) →
      (∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j) →
      (∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
        (1 : Matrix (Fin p) (Fin p) ℝ) j k) →
      ∀ {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin p) ℝ},
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P) →
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) →
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ₁ μ₂ : Fin 2 → ℝ)
      (X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ),
      μ₁ ⬝ᵥ μ₁ = 1 ∧ μ₂ ⬝ᵥ μ₂ = 1 ∧ (μ₂ = μ₁ ∨ μ₂ = -μ₁) ∧
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i)
        (Measure.pi fun j : Fin 2 ↦ gaussianReal (![μ₁, μ₂] t j) 1) P) ∧
      (∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
        IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P) ∧
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) ∧
      TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ 1) ∧
      ∀ κ : ℝ, κ < 1 → ¬ TendstoInMeasure P
        (fun N ω ↦ mergedAvgCondVar (X N · ω) / ensembleAvgCondVar (X N · ω))
        atTop (fun _ ↦ κ)) := by
  refine ⟨fun {Ω _ P _ p} hp {m l₁ l₂} hl₁ hl₂ hl_sum hn hprop₀ hprop₁ {ν μ₁ μ₂} hμ₁ hμ₂ hcoll
      hmem hmean hcov {X} hlaw hindep ↦ ?_, ?_⟩
  · have hc_sq : (μ₁ ⬝ᵥ μ₂) ^ 2 = 1 := by
      rcases hcoll with rfl | rfl
      · rw [hμ₁, one_pow]
      · rw [dotProduct_neg, hμ₁, neg_sq, one_pow]
    exact (collinear_ratio_tendstoInMeasure_one (by omega) hl₁ hl₂ hl_sum hn hprop₀ hprop₁
      hμ₁ hμ₂ hc_sq hmem hmean hcov hlaw hindep).2.2
  · let μ₁ : Fin 2 → ℝ := ![1, 0]
    let μ₂ : Fin 2 → ℝ := ![-1, 0]
    let μ : Fin 2 → Fin 2 → ℝ := ![μ₁, μ₂]
    let Ω := GaussianSampleSpace 2 2
    let P : Measure Ω := gaussianSampleMeasure μ
    let X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ :=
      fun N t ω ↦ Matrix.of fun i j ↦ ω.1 (i : ℕ) t j
    obtain ⟨hlaw, hindep_joint, hindep⟩ := gaussianSample_matrix_hasLaw_and_indep μ
    have hμ₁ : μ₁ ⬝ᵥ μ₁ = 1 := by simp [μ₁, dotProduct]
    have hμ₂ : μ₂ ⬝ᵥ μ₂ = 1 := by simp [μ₂, dotProduct]
    have hcoll : μ₂ = μ₁ ∨ μ₂ = -μ₁ := Or.inr (by ext j; fin_cases j <;> simp [μ₁, μ₂])
    have hc_sq : (μ₁ ⬝ᵥ μ₂) ^ 2 = 1 := by simp [μ₁, μ₂, dotProduct]
    have hn : Tendsto (fun N : ℕ ↦ (N + 1) + (N + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
    have hprop :
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have heq :
          (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ))) =
          fun _ ↦ (1 / 2 : ℝ) := by
        ext N
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        field_simp [hpos.ne']
        ring
      rw [heq]
      exact tendsto_const_nhds
    have hlim := (collinear_ratio_tendstoInMeasure_one (by decide : 0 < 2) (m := fun N _ ↦ N + 1)
      (l₁ := 1 / 2) (l₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hn hprop hprop
      (ν := fun t ↦ Measure.pi fun j : Fin 2 ↦ gaussianReal (μ t j) 1)
      (μ₁ := μ₁) (μ₂ := μ₂) hμ₁ hμ₂ hc_sq
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).1 j)
      (fun t j ↦ (pi_gaussianReal_mean_cov (μ t)).2.1 j)
      (fun t j k ↦ (pi_gaussianReal_mean_cov (μ t)).2.2 j k)
      hlaw hindep).2.2
    refine ⟨Ω, inferInstance, P, inferInstance, μ₁, μ₂, X,
      hμ₁, hμ₂, hcoll, hlaw, hindep_joint, hindep, hlim, fun κ hκ hlim_κ ↦ ?_⟩
    have hae := tendstoInMeasure_ae_unique hlim hlim_κ
    have h0 : P (Set.ofPred fun _ : Ω ↦ ¬ (1 : ℝ) = κ) = 0 := ae_iff.mp hae
    have huniv : (Set.ofPred fun _ : Ω ↦ ¬ (1 : ℝ) = κ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ ne_of_gt hκ
    rw [huniv, (instIsProbGaussianSampleMeasure μ).measure_univ] at h0
    exact one_ne_zero h0

end Theorem2

end Papers.arxiv_2106_02589
