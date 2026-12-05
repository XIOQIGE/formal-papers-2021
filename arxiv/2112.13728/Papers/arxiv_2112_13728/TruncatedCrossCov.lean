module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.WalkFactorization

/-!
# Uniform Cross-Covariance Asymptotics of Recentered Truncated Entries

This module proves that under the `(4 + ε)`-moment assumption `HasDysonEntryMoments` and
cross-covariance assumptions `HasDysonCrossCovariances`, the recentered truncated entry arrays
`recenteredTruncArray (Z i) P L (truncTau ε)` satisfy uniform-in-`(a, b)` convergence of:

1. Coordinate cross-covariances
   `𝔼[repr_u(\widetilde{Z}_i) repr_v(\widetilde{Z}_j)] → δ_{u v} ρ_{i j}(u) / β`,
2. Second moments `𝔼[‖\widetilde{Z}_i‖^2] → 1`, and
3. Fourth-moment cross-covariances `𝔼[‖\widetilde{Z}_i‖^2 ‖\widetilde{Z}_j‖^2] → c₂(i, j)`.

## Main declarations

- `Papers.arxiv_2112_13728.tendsto_recenteredTruncArray_coord_cov`: uniform coordinate
  cross-covariance convergence after truncation and recentering.
- `Papers.arxiv_2112_13728.tendsto_recenteredTruncArray_norm_sq`: uniform second-moment
  convergence `𝔼[‖\widetilde{Z}_i^{(L)}(a, b)‖^2] → 1`.
- `Papers.arxiv_2112_13728.tendsto_recenteredTruncArray_norm_sq_cov`: uniform fourth-moment
  cross-covariance convergence
  `𝔼[‖\widetilde{Z}_i^{(L)}(a, b)‖^2 ‖\widetilde{Z}_j^{(L)}(a, b)‖^2] → c₂(i, j)`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, invariance of
  asymptotic entry covariances under truncation at `L^τ` and recentering.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Truncated Entry Cross-Covariance Asymptotics -/

section TruncatedCrossCov

private lemma tendsto_finset_sum_nhds_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_indicator_gt_norm_sq_le {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z₁ Z₂ : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ₁ : HasDysonEntryMoments Z₁ P ε M) (hZ₂ : HasDysonEntryMoments Z₂ P ε M)
    {L τ : ℝ} (hL : 0 < L) (a b : ℕ) :
    ∫ ω, (if L ^ τ < ‖Z₁ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) ∂P ≤
      2 * M * L ^ (-(τ * (2 + ε))) := by
  have hmeas1 : Measurable fun ω ↦ if L ^ τ < ‖Z₁ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0 :=
    ((continuous_norm.pow 2).measurable.comp (hZ₂.2.2.1 a b)).ite
      ((continuous_norm.measurable.comp (hZ₁.2.2.1 a b)) measurableSet_Ioi) measurable_const
  have hmeas2 : Measurable fun ω ↦ if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0 :=
    ((continuous_norm.pow 2).measurable.comp (hZ₂.2.2.1 a b)).ite
      ((continuous_norm.measurable.comp (hZ₂.2.2.1 a b)) measurableSet_Ioi) measurable_const
  let S₁ : Set Ω := {ω | L ^ τ < ‖Z₁ a b ω‖}
  have hS₁ : MeasurableSet S₁ :=
    (continuous_norm.measurable.comp (hZ₁.2.2.1 a b)) measurableSet_Ioi
  have hdom : ∀ ω, (if L ^ τ < ‖Z₁ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) ≤
      S₁.indicator (fun _ ↦ L ^ (2 * τ)) ω +
        (if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) := fun ω ↦ by
    by_cases h1 : L ^ τ < ‖Z₁ a b ω‖
    · have h1S : ω ∈ S₁ := h1
      simp only [h1, ↓reduceIte, Set.indicator_of_mem h1S]
      by_cases h2 : L ^ τ < ‖Z₂ a b ω‖
      · simp only [h2, ↓reduceIte]
        linarith [Real.rpow_nonneg hL.le (2 * τ)]
      · simp only [h2, ↓reduceIte, add_zero]
        have h2le : ‖Z₂ a b ω‖ ≤ L ^ τ := not_lt.mp h2
        calc
          ‖Z₂ a b ω‖ ^ 2 ≤ (L ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2le 2
          _ = L ^ (2 * τ) := by
              rw [← Real.rpow_natCast (L ^ τ) 2, ← Real.rpow_mul hL.le]; congr 1; ring
    · simp only [h1, ↓reduceIte]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg hL.le _) ω)
        (by split_ifs <;> positivity)
  have hint_lhs : Integrable (fun ω ↦ if L ^ τ < ‖Z₁ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) P :=
    (hZ₂.integrable_norm_sq a b).mono' hmeas1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> simp)
  have hint_rhs2 : Integrable (fun ω ↦ if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) P :=
    (hZ₂.integrable_norm_sq a b).mono' hmeas2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> simp)
  have h1 := hZ₁.prob_norm_gt_le hL τ a b
  have h2 : ∫ ω, (if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) ∂P ≤
      M * L ^ (-((4 + ε - (2 : ℕ)) * τ)) :=
    hZ₂.integral_norm_pow_indicator_gt_le hL a b (k := 2) (by omega)
  have hexp_eq : 2 * τ + -(τ * (4 + ε)) = -(τ * (2 + ε)) := by ring
  have hexp_eq2 : -((4 + ε - (2 : ℕ)) * τ) = -(τ * (2 + ε)) := by push_cast; ring
  rw [hexp_eq2] at h2
  calc
    ∫ ω, (if L ^ τ < ‖Z₁ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) ∂P
        ≤ ∫ ω, (S₁.indicator (fun _ ↦ L ^ (2 * τ)) ω +
            (if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0)) ∂P :=
          integral_mono hint_lhs (((integrable_const _).indicator hS₁).add hint_rhs2) hdom
    _ = L ^ (2 * τ) * P.real S₁ +
          ∫ ω, (if L ^ τ < ‖Z₂ a b ω‖ then ‖Z₂ a b ω‖ ^ 2 else 0) ∂P := by
          rw [integral_add ((integrable_const _).indicator hS₁) hint_rhs2,
            integral_indicator hS₁, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    _ ≤ L ^ (2 * τ) * (M * L ^ (-(τ * (4 + ε)))) + M * L ^ (-(τ * (2 + ε))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL.le _)) h2
    _ = M * (L ^ (2 * τ) * L ^ (-(τ * (4 + ε)))) + M * L ^ (-(τ * (2 + ε))) := by ring
    _ = 2 * M * L ^ (-(τ * (2 + ε))) := by
          rw [← Real.rpow_add hL, hexp_eq]; ring

/-- Uniform-in-entry convergence of coordinate cross-covariances of `recenteredTruncArray`
to `δ_{u v} ρ(i, j, u) / β`. -/
theorem tendsto_recenteredTruncArray_coord_cov {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hMom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ)
    (i j : ι) (u v : Fin (dysonDim 𝔽)) :
    Tendsto (fun L : ℕ ↦
      ⨆ a : ℕ, ⨆ b : ℕ,
        |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω) u *
            dysonBasis.repr (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε) a b ω) v ∂P -
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0|)
      atTop (𝓝 0) := by
  have hε : 0 < ε := (hMom i).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  have hM_nn : 0 ≤ M := by
    have := (hMom i).2.2.2.2.2 0 0
    have hnn : 0 ≤ ∫ ω, ‖Z i 0 0 ω‖ ^ (4 + ε) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    linarith [this.2]
  let Cconst : ℝ := 9 * M + M ^ 2
  have hexp_pos : 0 < τ * (2 + ε) := by positivity
  have hlim0 : Tendsto (fun L : ℕ ↦ Cconst * (L : ℝ) ^ (-(τ * (2 + ε)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul Cconst
  refine squeeze_zero' (Eventually.of_forall fun L ↦ ?_) ?_ hlim0
  · refine Real.iSup_nonneg fun a ↦ Real.iSup_nonneg fun b ↦ abs_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    refine ciSup_le fun a ↦ ciSup_le fun b ↦ ?_
    let Zi := Z i a b
    let Zj := Z j a b
    let Zti := recenteredTruncArray (Z i) P (L : ℝ) τ a b
    let Ztj := recenteredTruncArray (Z j) P (L : ℝ) τ a b
    let μi := truncShift (Z i) P (L : ℝ) τ a b
    let μj := truncShift (Z j) P (L : ℝ) τ a b
    have hcov0 := (hCov.2 i j a b u v).2
    have hcov0_int := (hCov.2 i j a b u v).1
    have hcoord_le (x : 𝔽) (w : Fin (dysonDim 𝔽)) : |dysonBasis.repr x w| ≤ ‖x‖ :=
      (PiLp.norm_apply_le (dysonBasis.repr x) w).trans_eq (dysonBasis.repr.norm_map x)
    have hdiff_i (ω : Ω) : ‖Zti ω - Zi ω‖ ≤
        (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) + ‖μi‖ := by
      have heq : Zti ω - Zi ω =
          -(if (L : ℝ) ^ τ < ‖Zi ω‖ then Zi ω else 0) - μi := by
        dsimp [Zti, Zi, μi, recenteredTruncArray_def]
        rw [← sub_truncArray_eq_ite]
        abel
      rw [heq]
      calc
        ‖-(if (L : ℝ) ^ τ < ‖Zi ω‖ then Zi ω else 0) - μi‖
            ≤ ‖-(if (L : ℝ) ^ τ < ‖Zi ω‖ then Zi ω else 0)‖ + ‖μi‖ := norm_sub_le _ _
        _ = (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) + ‖μi‖ := by
            rw [norm_neg]; split_ifs <;> simp
    have hdiff_j (ω : Ω) : ‖Ztj ω - Zj ω‖ ≤
        (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖ := by
      have heq : Ztj ω - Zj ω =
          -(if (L : ℝ) ^ τ < ‖Zj ω‖ then Zj ω else 0) - μj := by
        dsimp [Ztj, Zj, μj, recenteredTruncArray_def]
        rw [← sub_truncArray_eq_ite]
        abel
      rw [heq]
      calc
        ‖-(if (L : ℝ) ^ τ < ‖Zj ω‖ then Zj ω else 0) - μj‖
            ≤ ‖-(if (L : ℝ) ^ τ < ‖Zj ω‖ then Zj ω else 0)‖ + ‖μj‖ := norm_sub_le _ _
        _ = (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖ := by
            rw [norm_neg]; split_ifs <;> simp
    have hZti_le (ω : Ω) : ‖Zti ω‖ ≤ ‖Zi ω‖ + ‖μi‖ := by
      calc
        ‖Zti ω‖ = ‖truncArray (Z i) (L : ℝ) τ a b ω - μi‖ := rfl
        _ ≤ ‖truncArray (Z i) (L : ℝ) τ a b ω‖ + ‖μi‖ := norm_sub_le _ _
        _ ≤ ‖Zi ω‖ + ‖μi‖ := by gcongr; exact norm_truncArray_le_norm _ _ _ _ _ _
    have hint_ti :
        Integrable (fun ω ↦ dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω) v) P := by
      refine Integrable.of_bound
        ((((PiLp.continuous_apply 2 _ u).comp dysonBasis.repr.continuous).measurable.comp
            (measurable_recenteredTruncArray (hMom i).2.2.1 P (L : ℝ) τ a b)).mul
          (((PiLp.continuous_apply 2 _ v).comp dysonBasis.repr.continuous).measurable.comp
            (measurable_recenteredTruncArray (hMom j).2.2.1 P (L : ℝ) τ a b))).aestronglyMeasurable
        ((2 * (L : ℝ) ^ τ) * (2 * (L : ℝ) ^ τ))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul
            ((hcoord_le _ _).trans ((hMom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω))
            ((hcoord_le _ _).trans ((hMom j).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω))
            (abs_nonneg _) (by positivity))
    have hμi_le : ‖μi‖ ≤ M * (L : ℝ) ^ (-(τ * (3 + ε))) := (hMom i).norm_truncShift_le hLpos τ a b
    have hμj_le : ‖μj‖ ≤ M * (L : ℝ) ^ (-(τ * (3 + ε))) := (hMom j).norm_truncShift_le hLpos τ a b
    have hpow_le : (L : ℝ) ^ (-(τ * (3 + ε))) ≤ (L : ℝ) ^ (-(τ * (2 + ε))) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    have hpow_sq : ((L : ℝ) ^ (-(τ * (3 + ε)))) ^ 2 ≤ (L : ℝ) ^ (-(τ * (2 + ε))) := by
      calc
        ((L : ℝ) ^ (-(τ * (3 + ε)))) ^ 2 = (L : ℝ) ^ (2 * -(τ * (3 + ε))) := by
            rw [← Real.rpow_natCast ((L : ℝ) ^ _), ← Real.rpow_mul hLpos.le]; congr 1; ring
        _ ≤ (L : ℝ) ^ (-(τ * (2 + ε))) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    have hpt : ∀ ω,
        |dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω) v -
          dysonBasis.repr (Zi ω) u * dysonBasis.repr (Zj ω) v| ≤
        (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) +
        (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) +
        (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) +
        (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) +
        ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2) + 2 * (‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2)) +
        ‖μi‖ * ‖μj‖ := fun ω ↦ by
      have h1 : dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω) v -
          dysonBasis.repr (Zi ω) u * dysonBasis.repr (Zj ω) v =
          dysonBasis.repr (Zti ω - Zi ω) u * dysonBasis.repr (Zj ω) v +
            dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω - Zj ω) v := by
        simp only [map_sub, PiLp.sub_apply]; ring
      rw [h1]
      have ha : |dysonBasis.repr (Zti ω - Zi ω) u * dysonBasis.repr (Zj ω) v| ≤
          ((if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) + ‖μi‖) * ‖Zj ω‖ := by
        rw [abs_mul]
        exact mul_le_mul ((hcoord_le _ _).trans (hdiff_i ω)) (hcoord_le _ _)
          (abs_nonneg _) (by positivity)
      have hb : |dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω - Zj ω) v| ≤
          (‖Zi ω‖ + ‖μi‖) * ((if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖) := by
        rw [abs_mul]
        exact mul_le_mul ((hcoord_le _ _).trans (hZti_le ω)) ((hcoord_le _ _).trans (hdiff_j ω))
          (abs_nonneg _) (by positivity)
      have hsq1 : (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) * ‖Zj ω‖ ≤
          (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) +
          (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) := by
        split_ifs
        · nlinarith [sq_nonneg (‖Zi ω‖ - ‖Zj ω‖)]
        · simp
      have hsq2 : ‖Zi ω‖ * (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) ≤
          (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) +
          (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) := by
        split_ifs
        · nlinarith [sq_nonneg (‖Zi ω‖ - ‖Zj ω‖)]
        · simp
      have hlin1 : ‖Zi ω‖ ≤ (1 + ‖Zi ω‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖Zi ω‖ - 1)]
      have hlin2 : ‖Zj ω‖ ≤ (1 + ‖Zj ω‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖Zj ω‖ - 1)]
      have hmu1 : ‖μj‖ * ‖Zi ω‖ ≤ ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hlin1 (norm_nonneg _)
      have hmu2 : ‖μi‖ * ‖Zj ω‖ ≤ ‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hlin2 (norm_nonneg _)
      have hmu_le : ‖μi‖ * (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) ≤
          ‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        split_ifs
        · exact hlin2
        · positivity
      have hexp_lhs : ((if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) + ‖μi‖) * ‖Zj ω‖ +
          (‖Zi ω‖ + ‖μi‖) * ((if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖) =
          (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) * ‖Zj ω‖ + ‖μi‖ * ‖Zj ω‖ +
          ‖Zi ω‖ * (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖ * ‖Zi ω‖ +
          ‖μi‖ * (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μi‖ * ‖μj‖ := by ring
      calc
        |dysonBasis.repr (Zti ω - Zi ω) u * dysonBasis.repr (Zj ω) v +
            dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω - Zj ω) v|
            ≤ |dysonBasis.repr (Zti ω - Zi ω) u * dysonBasis.repr (Zj ω) v| +
              |dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω - Zj ω) v| := abs_add_le _ _
        _ ≤ ((if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ else 0) + ‖μi‖) * ‖Zj ω‖ +
              (‖Zi ω‖ + ‖μi‖) * ((if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ else 0) + ‖μj‖) :=
            add_le_add ha hb
        _ ≤ (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) +
            ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2) + 2 * (‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2)) +
            ‖μi‖ * ‖μj‖ := by
            rw [hexp_lhs]; linarith
    have h_it1 := (hMom i).integral_norm_pow_indicator_gt_le (τ := τ) hLpos a b (k := 2) (by omega)
    have h_it2 := integral_indicator_gt_norm_sq_le (τ := τ) (hMom i) (hMom j) hLpos a b
    have h_it3 := (hMom j).integral_norm_pow_indicator_gt_le (τ := τ) hLpos a b (k := 2) (by omega)
    have h_it4 := integral_indicator_gt_norm_sq_le (τ := τ) (hMom j) (hMom i) hLpos a b
    have hexp2 : -((4 + ε - (2 : ℕ)) * τ) = -(τ * (2 + ε)) := by push_cast; ring
    rw [hexp2] at h_it1 h_it3
    have hint_t1 : Integrable (fun ω ↦ if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) P :=
      (hMom i).integrable_norm_sq a b |>.mono'
        (((continuous_norm.pow 2).measurable.comp ((hMom i).2.2.1 a b)).ite
          ((continuous_norm.measurable.comp ((hMom i).2.2.1 a b)) measurableSet_Ioi)
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [Zi])
    have hint_t2 : Integrable (fun ω ↦ if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) P :=
      (hMom j).integrable_norm_sq a b |>.mono'
        (((continuous_norm.pow 2).measurable.comp ((hMom j).2.2.1 a b)).ite
          ((continuous_norm.measurable.comp ((hMom i).2.2.1 a b)) measurableSet_Ioi)
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [Zj])
    have hint_t3 : Integrable (fun ω ↦ if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) P :=
      (hMom j).integrable_norm_sq a b |>.mono'
        (((continuous_norm.pow 2).measurable.comp ((hMom j).2.2.1 a b)).ite
          ((continuous_norm.measurable.comp ((hMom j).2.2.1 a b)) measurableSet_Ioi)
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [Zj])
    have hint_t4 : Integrable (fun ω ↦ if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) P :=
      (hMom i).integrable_norm_sq a b |>.mono'
        (((continuous_norm.pow 2).measurable.comp ((hMom i).2.2.1 a b)).ite
          ((continuous_norm.measurable.comp ((hMom j).2.2.1 a b)) measurableSet_Ioi)
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [Zi])
    have hint_s1 : Integrable (fun ω ↦ ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2)) P :=
      (((integrable_const (1 : ℝ)).add ((hMom i).integrable_norm_sq a b)).div_const 2).const_mul _
    have hint_s2 : Integrable (fun ω ↦ 2 * (‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2))) P :=
      ((((integrable_const (1 : ℝ)).add ((hMom j).integrable_norm_sq a b)).div_const 2).const_mul
        _).const_mul 2
    have hint_s3 : Integrable (fun _ : Ω ↦ ‖μi‖ * ‖μj‖) P := integrable_const _
    have h_is1 : ∫ ω, ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2) ∂P = ‖μj‖ := by
      rw [integral_const_mul, integral_div,
        integral_add (integrable_const (1 : ℝ)) ((hMom i).integrable_norm_sq a b),
        integral_const, smul_eq_mul, probReal_univ, one_mul, (hMom i).integral_norm_sq_eq_one a b]
      ring
    have h_is2 : ∫ ω, 2 * (‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2)) ∂P = 2 * ‖μi‖ := by
      rw [integral_const_mul, integral_const_mul, integral_div,
        integral_add (integrable_const (1 : ℝ)) ((hMom j).integrable_norm_sq a b),
        integral_const, smul_eq_mul, probReal_univ, one_mul, (hMom j).integral_norm_sq_eq_one a b]
      ring
    have h12 := integral_add hint_t1 hint_t2
    have h123 := integral_add (hint_t1.add hint_t2) hint_t3
    have h1234 := integral_add ((hint_t1.add hint_t2).add hint_t3) hint_t4
    have h12345 := integral_add (((hint_t1.add hint_t2).add hint_t3).add hint_t4) hint_s1
    have h123456 :=
      integral_add ((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_s1) hint_s2
    have h1234567 :=
      integral_add (((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_s1).add hint_s2)
        hint_s3
    rw [← hcov0, ← integral_sub hint_ti hcov0_int]
    calc
      |∫ ω, (dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω) v -
          dysonBasis.repr (Zi ω) u * dysonBasis.repr (Zj ω) v) ∂P|
          ≤ ∫ ω, |dysonBasis.repr (Zti ω) u * dysonBasis.repr (Ztj ω) v -
              dysonBasis.repr (Zi ω) u * dysonBasis.repr (Zj ω) v| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) +
            (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) +
            ‖μj‖ * ((1 + ‖Zi ω‖ ^ 2) / 2) + 2 * (‖μi‖ * ((1 + ‖Zj ω‖ ^ 2) / 2)) +
            ‖μi‖ * ‖μj‖) ∂P :=
            integral_mono (hint_ti.sub hcov0_int).abs
              ((((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_s1).add hint_s2).add
                hint_s3) hpt
      _ = (∫ ω, (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zi ω‖ ^ 2 else 0) ∂P) +
          (∫ ω, (if (L : ℝ) ^ τ < ‖Zi ω‖ then ‖Zj ω‖ ^ 2 else 0) ∂P) +
          (∫ ω, (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zj ω‖ ^ 2 else 0) ∂P) +
          (∫ ω, (if (L : ℝ) ^ τ < ‖Zj ω‖ then ‖Zi ω‖ ^ 2 else 0) ∂P) +
          ‖μj‖ + 2 * ‖μi‖ + ‖μi‖ * ‖μj‖ := by
            dsimp only [Pi.add_apply] at h12 h123 h1234 h12345 h123456 h1234567
            rw [h1234567, h123456, h12345, h1234, h123, h12, h_is1, h_is2,
              integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ M * (L : ℝ) ^ (-(τ * (2 + ε))) + 2 * M * (L : ℝ) ^ (-(τ * (2 + ε))) +
          M * (L : ℝ) ^ (-(τ * (2 + ε))) + 2 * M * (L : ℝ) ^ (-(τ * (2 + ε))) +
          M * (L : ℝ) ^ (-(τ * (3 + ε))) + 2 * (M * (L : ℝ) ^ (-(τ * (3 + ε)))) +
          (M * (L : ℝ) ^ (-(τ * (3 + ε)))) * (M * (L : ℝ) ^ (-(τ * (3 + ε)))) := by
            gcongr
      _ ≤ 6 * M * (L : ℝ) ^ (-(τ * (2 + ε))) + 3 * M * (L : ℝ) ^ (-(τ * (2 + ε))) +
          M ^ 2 * (L : ℝ) ^ (-(τ * (2 + ε))) := by
            have h1 : M * (L : ℝ) ^ (-(τ * (3 + ε))) ≤ M * (L : ℝ) ^ (-(τ * (2 + ε))) :=
              mul_le_mul_of_nonneg_left hpow_le hM_nn
            have h2 : (M * (L : ℝ) ^ (-(τ * (3 + ε)))) * (M * (L : ℝ) ^ (-(τ * (3 + ε)))) ≤
                M ^ 2 * (L : ℝ) ^ (-(τ * (2 + ε))) := by
              calc
                (M * (L : ℝ) ^ (-(τ * (3 + ε)))) * (M * (L : ℝ) ^ (-(τ * (3 + ε))))
                    = M ^ 2 * ((L : ℝ) ^ (-(τ * (3 + ε)))) ^ 2 := by ring
                _ ≤ M ^ 2 * (L : ℝ) ^ (-(τ * (2 + ε))) :=
                    mul_le_mul_of_nonneg_left hpow_sq (sq_nonneg M)
            linarith
      _ ≤ Cconst * (L : ℝ) ^ (-(τ * (2 + ε))) := by
            dsimp [Cconst]
            have hp_nn : 0 ≤ (L : ℝ) ^ (-(τ * (2 + ε))) := Real.rpow_nonneg hLpos.le _
            nlinarith [sq_nonneg M]

/-- Uniform-in-entry convergence of `𝔼[‖\widetilde{Z}_i^{(L)}(a, b)‖^2]` to `1`. -/
theorem tendsto_recenteredTruncArray_norm_sq {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hMom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ) (i : ι) :
    Tendsto (fun L : ℕ ↦
      ⨆ a : ℕ, ⨆ b : ℕ,
        |∫ ω, ‖recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω‖ ^ 2 ∂P - 1|)
      atTop (𝓝 0) := by
  have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  have hsum_coord :
      Tendsto (fun L : ℕ ↦ ∑ u : Fin (dysonDim 𝔽),
        ⨆ a : ℕ, ⨆ b : ℕ,
          |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω) u *
              dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω) u ∂P -
            (1 / (dysonDim 𝔽 : ℝ))|)
        atTop (𝓝 0) := by
    refine tendsto_finset_sum_nhds_zero Finset.univ _ fun u _ ↦ ?_
    have hρ1 : ρ i i u / (dysonDim 𝔽 : ℝ) = 1 / (dysonDim 𝔽 : ℝ) := by
      have hc := (hCov.2 i i 0 0 u u).2
      simp only [↓reduceIte] at hc
      rw [← hc]
      simpa [sq] using ((hMom i).2.2.2.2.1 0 0 u).2
    have h := tendsto_recenteredTruncArray_coord_cov hMom hCov i i u u
    simpa [hρ1] using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun L ↦ ciSup_le fun a ↦ ciSup_le fun b ↦ ?_) hsum_coord
  have hrecenter0 (a' b' : ℕ) :
      recenteredTruncArray (Z i) P (0 : ℝ) (truncTau ε) a' b' = 0 := by
    ext ω
    have hite :
        (fun ω' ↦ if ‖Z i a' b' ω'‖ ≤ (0 : ℝ) ^ truncTau ε then Z i a' b' ω' else 0) = 0 := by
      ext ω'
      rw [Real.zero_rpow (truncTau_pos (hMom i).1).ne']
      by_cases hz : Z i a' b' ω' = 0
      · simp [hz]
      · simp [not_le.mpr (norm_pos_iff.mpr hz)]
    have hval : (if ‖Z i a' b' ω‖ ≤ (0 : ℝ) ^ truncTau ε then Z i a' b' ω else 0) = 0 :=
      congrFun hite ω
    simp [truncArray_def, truncShift_def, hval, hite]
  have hint_u (a' b' : ℕ) (u : Fin (dysonDim 𝔽)) :
      Integrable (fun ω ↦
        dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ^ 2) P := by
    by_cases hL : 1 ≤ L
    · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      refine Integrable.of_bound
        (((PiLp.continuous_apply 2 _ u).comp dysonBasis.repr.continuous).pow 2 |>.measurable.comp
          (measurable_recenteredTruncArray (hMom i).2.2.1 P
            (L : ℝ) (truncTau ε) a' b')).aestronglyMeasurable
        ((2 * (L : ℝ) ^ truncTau ε) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          have hc :
              |dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u| ≤
              2 * (L : ℝ) ^ truncTau ε :=
            ((PiLp.norm_apply_le _ u).trans_eq (dysonBasis.repr.norm_map _)).trans
              ((hMom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hMom i).1).le a' b' ω)
          exact pow_le_pow_left₀ (abs_nonneg _) hc 2)
    · have hL0 : L = 0 := by omega
      subst hL0
      rw [Nat.cast_zero, hrecenter0 a' b']
      simp
  have heq : ∫ ω, ‖recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω‖ ^ 2 ∂P - 1 =
      ∑ u : Fin (dysonDim 𝔽),
        (∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω) u *
            dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω) u ∂P -
          1 / (dysonDim 𝔽 : ℝ)) := by
    simp_rw [norm_sq_eq_sum_sq_repr, sq]
    rw [integral_finsetSum _ fun u _ ↦ by simpa [sq] using hint_u a b u,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel hdim_ne]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  have hterm_le (a' b' : ℕ) :
      |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
          dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P -
        1 / (dysonDim 𝔽 : ℝ)| ≤ 2 * ((2 * (L : ℝ) ^ truncTau ε) ^ 2 + 1) := by
    have hd1 : 1 / (dysonDim 𝔽 : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (dysonDim_pos 𝔽))]
      exact_mod_cast dysonDim_pos 𝔽
    have hd0 : 0 ≤ 1 / (dysonDim 𝔽 : ℝ) := by positivity
    by_cases hL : 1 ≤ L
    · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hbd :
          |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
          dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P| ≤
          (2 * (L : ℝ) ^ truncTau ε) ^ 2 := by
        calc
          _ ≤ ∫ ω, |dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
              dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u| ∂P :=
            abs_integral_le_integral_abs
          _ ≤ ∫ _ω : Ω, (2 * (L : ℝ) ^ truncTau ε) ^ 2 ∂P :=
            integral_mono (by simpa [sq] using (hint_u a' b' u).abs) (integrable_const _) fun ω ↦ by
              have hc :
                  |dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u| ≤
                  2 * (L : ℝ) ^ truncTau ε :=
                ((PiLp.norm_apply_le _ u).trans_eq (dysonBasis.repr.norm_map _)).trans
                  ((hMom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hMom i).1).le a' b' ω)
              rw [abs_mul, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
          _ = (2 * (L : ℝ) ^ truncTau ε) ^ 2 := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have htri :
          |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
          dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P -
          1 / (dysonDim 𝔽 : ℝ)| ≤
          |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
            dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P| +
          1 / (dysonDim 𝔽 : ℝ) := by
        simpa [abs_of_nonneg hd0] using
          abs_sub_le
            (∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
              dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P)
            0 (1 / (dysonDim 𝔽 : ℝ))
      linarith [sq_nonneg (2 * (L : ℝ) ^ truncTau ε)]
    · have hL0 : L = 0 := by omega
      subst hL0
      rw [Nat.cast_zero, hrecenter0 a' b']
      simp only [Pi.zero_apply, map_zero, PiLp.zero_apply, zero_mul, integral_zero, zero_sub,
        abs_neg, abs_of_nonneg hd0]
      linarith [sq_nonneg (2 * (0 : ℝ) ^ truncTau ε)]
  have hb1 : BddAbove (Set.range fun b' : ℕ ↦
      |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b' ω) u *
          dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b' ω) u ∂P -
        1 / (dysonDim 𝔽 : ℝ)|) :=
    ⟨2 * ((2 * (L : ℝ) ^ truncTau ε) ^ 2 + 1), by rintro _ ⟨b', rfl⟩; exact hterm_le a b'⟩
  have hb2 : BddAbove (Set.range fun a' : ℕ ↦ ⨆ b' : ℕ,
      |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u *
          dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a' b' ω) u ∂P -
        1 / (dysonDim 𝔽 : ℝ)|) :=
    ⟨2 * ((2 * (L : ℝ) ^ truncTau ε) ^ 2 + 1), by
      rintro _ ⟨a', rfl⟩; exact ciSup_le fun b' ↦ hterm_le a' b'⟩
  exact (le_ciSup hb1 b).trans (le_ciSup hb2 a)

private lemma real_abs_sub_le_add_of_nonneg {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |x - y| ≤ x + y := by
  rw [abs_le]; constructor <;> linarith

/-- Uniform-in-entry convergence of
`𝔼[‖\widetilde{Z}_i^{(L)}(a, b)‖^2 ‖\widetilde{Z}_j^{(L)}(a, b)‖^2]`
to `c₂(i, j)`. -/
theorem tendsto_recenteredTruncArray_norm_sq_cov {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hMom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ) (i j : ι) :
    Tendsto (fun L : ℕ ↦
      ⨆ a : ℕ, ⨆ b : ℕ,
        |∫ ω, ‖recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε) a b ω‖ ^ 2 *
            ‖recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε) a b ω‖ ^ 2 ∂P - c₂ i j|)
      atTop (𝓝 0) := by
  have hε : 0 < ε := (hMom i).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  have hM_nn : 0 ≤ M := by
    have := (hMom i).2.2.2.2.2 0 0
    have hnn : 0 ≤ ∫ ω, ‖Z i 0 0 ω‖ ^ (4 + ε) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    linarith [this.2]
  let Cconst : ℝ := 40 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4
  have hexp_pos : 0 < τ * ε := by positivity
  have hlim0 : Tendsto (fun L : ℕ ↦ Cconst * (L : ℝ) ^ (-(τ * ε))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul Cconst
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) ?_ hlim0
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hB_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ τ := Real.one_le_rpow hL1 hτ_pos.le
  refine ciSup_le fun a ↦ ciSup_le fun b ↦ ?_
  set Zi := Z i a b
  set Zj := Z j a b
  set Zti := recenteredTruncArray (Z i) P (L : ℝ) τ a b
  set Ztj := recenteredTruncArray (Z j) P (L : ℝ) τ a b
  set μi := truncShift (Z i) P (L : ℝ) τ a b
  set μj := truncShift (Z j) P (L : ℝ) τ a b
  have hcov0 := (hCov.1 i j a b).2
  have hcov0_int := (hCov.1 i j a b).1
  have hμi_le : ‖μi‖ ≤ M * (L : ℝ) ^ (-(τ * (3 + ε))) := (hMom i).norm_truncShift_le hLpos τ a b
  have hμj_le : ‖μj‖ ≤ M * (L : ℝ) ^ (-(τ * (3 + ε))) := (hMom j).norm_truncShift_le hLpos τ a b
  have hμi_le1 : ‖μi‖ ≤ M := by
    have hp1 : (L : ℝ) ^ (-(τ * (3 + ε))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by nlinarith)
    nlinarith [norm_nonneg μi]
  have hμj_le1 : ‖μj‖ ≤ M := by
    have hp1 : (L : ℝ) ^ (-(τ * (3 + ε))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by nlinarith)
    nlinarith [norm_nonneg μj]
  set cGood : ℝ := (‖μi‖ * (2 + M) * (1 + M) ^ 2 + ‖μj‖ * (2 + M)) * (L : ℝ) ^ (3 * τ)
  have hpt : ∀ ω,
      |‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 - ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2| ≤
      cGood +
      (if (L : ℝ) ^ τ < ‖Zi ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 + ‖Zi ω‖ ^ 4 else 0) +
      (if (L : ℝ) ^ τ < ‖Zj ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Zj ω‖ ^ 2 + ‖Zj ω‖ ^ 4 else 0) := fun ω ↦ by
    have hZti_bd : ‖Zti ω‖ ≤ 2 * (L : ℝ) ^ τ :=
      (hMom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
    have hZtj_bd : ‖Ztj ω‖ ≤ 2 * (L : ℝ) ^ τ :=
      (hMom j).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
    have hZprod_bd : ‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 ≤ 16 * (L : ℝ) ^ (4 * τ) := by
      have h1 : ‖Zti ω‖ ^ 2 ≤ 4 * (L : ℝ) ^ (2 * τ) := by
        calc
          ‖Zti ω‖ ^ 2 ≤ (2 * (L : ℝ) ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZti_bd 2
          _ = 4 * ((L : ℝ) ^ τ) ^ 2 := by ring
          _ = 4 * (L : ℝ) ^ (2 * τ) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 2; ring
      have h2 : ‖Ztj ω‖ ^ 2 ≤ 4 * (L : ℝ) ^ (2 * τ) := by
        calc
          ‖Ztj ω‖ ^ 2 ≤ (2 * (L : ℝ) ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZtj_bd 2
          _ = 4 * ((L : ℝ) ^ τ) ^ 2 := by ring
          _ = 4 * (L : ℝ) ^ (2 * τ) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 2; ring
      calc
        ‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 ≤ (4 * (L : ℝ) ^ (2 * τ)) * (4 * (L : ℝ) ^ (2 * τ)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = 16 * ((L : ℝ) ^ (2 * τ) * (L : ℝ) ^ (2 * τ)) := by ring
        _ = 16 * (L : ℝ) ^ (4 * τ) := by
          rw [← Real.rpow_add hLpos]; congr 2; ring
    have hcGood_nn : 0 ≤ cGood := by dsimp [cGood]; positivity
    by_cases h1 : (L : ℝ) ^ τ < ‖Zi ω‖
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (L : ℝ) ^ τ < ‖Zj ω‖
      · simp only [h2, ↓reduceIte]
        have ham : ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2 ≤ ‖Zi ω‖ ^ 4 + ‖Zj ω‖ ^ 4 := by
          nlinarith [sq_nonneg (‖Zi ω‖ ^ 2 - ‖Zj ω‖ ^ 2)]
        have habs := real_abs_sub_le_add_of_nonneg
          (mul_nonneg (sq_nonneg ‖Zti ω‖) (sq_nonneg ‖Ztj ω‖))
          (mul_nonneg (sq_nonneg ‖Zi ω‖) (sq_nonneg ‖Zj ω‖))
        have hpos1 : 0 ≤ (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 := by positivity
        have hpos2 : 0 ≤ (L : ℝ) ^ (2 * τ) * ‖Zj ω‖ ^ 2 := by positivity
        have h16 : 0 ≤ 16 * (L : ℝ) ^ (4 * τ) := by positivity
        linarith
      · simp only [h2, ↓reduceIte, add_zero]
        have h2le : ‖Zj ω‖ ≤ (L : ℝ) ^ τ := not_lt.mp h2
        have h2sq : ‖Zj ω‖ ^ 2 ≤ (L : ℝ) ^ (2 * τ) := by
          calc
            ‖Zj ω‖ ^ 2 ≤ ((L : ℝ) ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2le 2
            _ = (L : ℝ) ^ (2 * τ) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 1; ring
        have hprod2 : ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2 ≤ (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Zi ω‖]
        have habs := real_abs_sub_le_add_of_nonneg
          (mul_nonneg (sq_nonneg ‖Zti ω‖) (sq_nonneg ‖Ztj ω‖))
          (mul_nonneg (sq_nonneg ‖Zi ω‖) (sq_nonneg ‖Zj ω‖))
        have h4nn : 0 ≤ ‖Zi ω‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
        linarith
    · simp only [h1, ↓reduceIte]
      have h1le : ‖Zi ω‖ ≤ (L : ℝ) ^ τ := not_lt.mp h1
      have h1sq : ‖Zi ω‖ ^ 2 ≤ (L : ℝ) ^ (2 * τ) := by
        calc
          ‖Zi ω‖ ^ 2 ≤ ((L : ℝ) ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1le 2
          _ = (L : ℝ) ^ (2 * τ) := by
            rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 1; ring
      by_cases h2 : (L : ℝ) ^ τ < ‖Zj ω‖
      · simp only [h2, ↓reduceIte]
        have hprod1 : ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2 ≤ (L : ℝ) ^ (2 * τ) * ‖Zj ω‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Zj ω‖]
        have habs := real_abs_sub_le_add_of_nonneg
          (mul_nonneg (sq_nonneg ‖Zti ω‖) (sq_nonneg ‖Ztj ω‖))
          (mul_nonneg (sq_nonneg ‖Zi ω‖) (sq_nonneg ‖Zj ω‖))
        have h4nn : 0 ≤ ‖Zj ω‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
        linarith
      · simp only [h2, ↓reduceIte, add_zero]
        have h2le : ‖Zj ω‖ ≤ (L : ℝ) ^ τ := not_lt.mp h2
        have h2sq : ‖Zj ω‖ ^ 2 ≤ (L : ℝ) ^ (2 * τ) := by
          calc
            ‖Zj ω‖ ^ 2 ≤ ((L : ℝ) ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2le 2
            _ = (L : ℝ) ^ (2 * τ) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 1; ring
        have hti_eq : Zti ω = Zi ω - μi := by
          simp [Zti, Zi, μi, truncArray_def, not_lt.mpr h1le]
        have htj_eq : Ztj ω = Zj ω - μj := by
          simp [Ztj, Zj, μj, truncArray_def, not_lt.mpr h2le]
        have hdi : |‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2| ≤ ‖μi‖ * (2 + M) * (L : ℝ) ^ τ := by
          have hd : |‖Zti ω‖ - ‖Zi ω‖| ≤ ‖μi‖ := by
            rw [hti_eq]; simpa using abs_norm_sub_norm_le (Zi ω - μi) (Zi ω)
          have hs : ‖Zti ω‖ + ‖Zi ω‖ ≤ (2 + M) * (L : ℝ) ^ τ := by
            have hni : ‖Zti ω‖ ≤ ‖Zi ω‖ + ‖μi‖ := by
              rw [hti_eq]; exact norm_sub_le _ _
            nlinarith [norm_nonneg (Zi ω), norm_nonneg μi]
          have hfact : |‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2| = |‖Zti ω‖ - ‖Zi ω‖| * (‖Zti ω‖ + ‖Zi ω‖) := by
            rw [show ‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2 = (‖Zti ω‖ - ‖Zi ω‖) * (‖Zti ω‖ + ‖Zi ω‖) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [hfact]
          calc
            |‖Zti ω‖ - ‖Zi ω‖| * (‖Zti ω‖ + ‖Zi ω‖) ≤ ‖μi‖ * ((2 + M) * (L : ℝ) ^ τ) :=
              mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖μi‖ * (2 + M) * (L : ℝ) ^ τ := by ring
        have hdj : |‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2| ≤ ‖μj‖ * (2 + M) * (L : ℝ) ^ τ := by
          have hd : |‖Ztj ω‖ - ‖Zj ω‖| ≤ ‖μj‖ := by
            rw [htj_eq]; simpa using abs_norm_sub_norm_le (Zj ω - μj) (Zj ω)
          have hs : ‖Ztj ω‖ + ‖Zj ω‖ ≤ (2 + M) * (L : ℝ) ^ τ := by
            have hnj : ‖Ztj ω‖ ≤ ‖Zj ω‖ + ‖μj‖ := by
              rw [htj_eq]; exact norm_sub_le _ _
            nlinarith [norm_nonneg (Zj ω), norm_nonneg μj]
          have hfact : |‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2| = |‖Ztj ω‖ - ‖Zj ω‖| * (‖Ztj ω‖ + ‖Zj ω‖) := by
            rw [show ‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2 = (‖Ztj ω‖ - ‖Zj ω‖) * (‖Ztj ω‖ + ‖Zj ω‖) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [hfact]
          calc
            |‖Ztj ω‖ - ‖Zj ω‖| * (‖Ztj ω‖ + ‖Zj ω‖) ≤ ‖μj‖ * ((2 + M) * (L : ℝ) ^ τ) :=
              mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖μj‖ * (2 + M) * (L : ℝ) ^ τ := by ring
        have htjsq : ‖Ztj ω‖ ^ 2 ≤ (1 + M) ^ 2 * (L : ℝ) ^ (2 * τ) := by
          have hnj : ‖Ztj ω‖ ≤ (1 + M) * (L : ℝ) ^ τ := by
            have hnj' : ‖Ztj ω‖ ≤ ‖Zj ω‖ + ‖μj‖ := by rw [htj_eq]; exact norm_sub_le _ _
            nlinarith [norm_nonneg (Zj ω), norm_nonneg μj]
          calc
            ‖Ztj ω‖ ^ 2 ≤ ((1 + M) * (L : ℝ) ^ τ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnj 2
            _ = (1 + M) ^ 2 * ((L : ℝ) ^ τ) ^ 2 := by ring
            _ = (1 + M) ^ 2 * (L : ℝ) ^ (2 * τ) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ τ) 2, ← Real.rpow_mul hLpos.le]; congr 2; ring
        have hsplit : ‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 - ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2 =
            (‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2) * ‖Ztj ω‖ ^ 2 +
              ‖Zi ω‖ ^ 2 * (‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2) := by ring
        have hL3 : (L : ℝ) ^ τ * (L : ℝ) ^ (2 * τ) = (L : ℝ) ^ (3 * τ) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        have hL3' : (L : ℝ) ^ (2 * τ) * (L : ℝ) ^ τ = (L : ℝ) ^ (3 * τ) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        calc
          |‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 - ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2|
              ≤ |(‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2) * ‖Ztj ω‖ ^ 2| +
                |‖Zi ω‖ ^ 2 * (‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2)| := by rw [hsplit]; exact abs_add_le _ _
          _ = |‖Zti ω‖ ^ 2 - ‖Zi ω‖ ^ 2| * ‖Ztj ω‖ ^ 2 +
                ‖Zi ω‖ ^ 2 * |‖Ztj ω‖ ^ 2 - ‖Zj ω‖ ^ 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖Ztj ω‖),
                abs_of_nonneg (sq_nonneg ‖Zi ω‖)]
          _ ≤ (‖μi‖ * (2 + M) * (L : ℝ) ^ τ) * ((1 + M) ^ 2 * (L : ℝ) ^ (2 * τ)) +
                (L : ℝ) ^ (2 * τ) * (‖μj‖ * (2 + M) * (L : ℝ) ^ τ) :=
              add_le_add
                (mul_le_mul hdi htjsq (sq_nonneg _) (by positivity))
                (mul_le_mul h1sq hdj (abs_nonneg _) (by positivity))
          _ = cGood := by
              calc
                ‖μi‖ * (2 + M) * (L : ℝ) ^ τ * ((1 + M) ^ 2 * (L : ℝ) ^ (2 * τ)) +
                    (L : ℝ) ^ (2 * τ) * (‖μj‖ * (2 + M) * (L : ℝ) ^ τ)
                    = ‖μi‖ * (2 + M) * (1 + M) ^ 2 * ((L : ℝ) ^ τ * (L : ℝ) ^ (2 * τ)) +
                        ‖μj‖ * (2 + M) * ((L : ℝ) ^ (2 * τ) * (L : ℝ) ^ τ) := by ring
                _ = cGood := by rw [hL3, hL3']; ring
  have hint_ti : Integrable (fun ω ↦ ‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2) P := by
    refine Integrable.of_bound
      ((((continuous_norm.pow 2).measurable.comp
          (measurable_recenteredTruncArray (hMom i).2.2.1 P (L : ℝ) τ a b)).mul
        ((continuous_norm.pow 2).measurable.comp
          (measurable_recenteredTruncArray (hMom j).2.2.1 P (L : ℝ) τ a b)))).aestronglyMeasurable
      ((2 * (L : ℝ) ^ τ) ^ 2 * (2 * (L : ℝ) ^ τ) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _)
            ((hMom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω) 2)
          (pow_le_pow_left₀ (norm_nonneg _)
            ((hMom j).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω) 2)
          (sq_nonneg _) (by positivity))
  have hbad_bound {Z₀ : ℕ → ℕ → Ω → 𝔽} (hZ₀ : HasDysonEntryMoments Z₀ P ε M) :
      Integrable (fun ω ↦ if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Z₀ a b ω‖ ^ 2 + ‖Z₀ a b ω‖ ^ 4 else 0) P ∧
      ∫ ω, (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Z₀ a b ω‖ ^ 2 + ‖Z₀ a b ω‖ ^ 4 else 0) ∂P ≤
        18 * M * (L : ℝ) ^ (-(τ * ε)) := by
    let S₀ : Set Ω := {ω | (L : ℝ) ^ τ < ‖Z₀ a b ω‖}
    have hS₀ : MeasurableSet S₀ :=
      (continuous_norm.measurable.comp (hZ₀.2.2.1 a b)) measurableSet_Ioi
    have h4int : Integrable (fun ω ↦ ‖Z₀ a b ω‖ ^ 4) P := by
      have hm4 : Measurable fun ω ↦ ‖Z₀ a b ω‖ ^ 4 :=
        (continuous_norm.pow 4).measurable.comp (hZ₀.2.2.1 a b)
      refine ((integrable_const (1 : ℝ)).add (hZ₀.2.2.2.2.2 a b).1).mono' hm4.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      by_cases h1 : ‖Z₀ a b ω‖ ≤ 1
      · have : ‖Z₀ a b ω‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
        dsimp only [Pi.add_apply]
        linarith [Real.rpow_nonneg (norm_nonneg (Z₀ a b ω)) (4 + ε)]
      · push Not at h1
        have h4 : ‖Z₀ a b ω‖ ^ 4 ≤ ‖Z₀ a b ω‖ ^ (4 + ε) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num; linarith [hZ₀.1])
        dsimp only [Pi.add_apply]
        linarith
    have hint_dom1b : Integrable
        (fun ω ↦ (L : ℝ) ^ (2 * τ) * (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0)) P :=
      ((hZ₀.integrable_norm_sq a b).mono'
        (((continuous_norm.pow 2).measurable.comp (hZ₀.2.2.1 a b)).ite
          hS₀ measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, Pi.pow_apply]
          have hnn : (0 : ℝ) ≤ (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0) := by
            split_ifs <;> positivity
          rw [Real.norm_of_nonneg hnn]
          split_ifs <;> simp)).const_mul _
    have hint_dom1 : Integrable (fun ω ↦ S₀.indicator (fun _ ↦ 16 * (L : ℝ) ^ (4 * τ)) ω +
        (L : ℝ) ^ (2 * τ) * (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0)) P :=
      ((integrable_const _).indicator hS₀).add hint_dom1b
    have hint_dom2 : Integrable
        (fun ω ↦ if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 4 else 0) P :=
      h4int.mono'
        (((continuous_norm.pow 4).measurable.comp (hZ₀.2.2.1 a b)).ite
          hS₀ measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp)
    have hrew : (fun ω ↦ if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Z₀ a b ω‖ ^ 2 + ‖Z₀ a b ω‖ ^ 4 else 0) =
        fun ω ↦ S₀.indicator (fun _ ↦ 16 * (L : ℝ) ^ (4 * τ)) ω +
          (L : ℝ) ^ (2 * τ) * (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0) +
          (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 4 else 0) := by
      ext ω; by_cases h : (L : ℝ) ^ τ < ‖Z₀ a b ω‖
      · have hS : ω ∈ S₀ := h
        simp [h, Set.indicator_of_mem hS]
      · have hS : ω ∉ S₀ := h
        simp [h, Set.indicator_of_notMem hS]
    refine ⟨hrew ▸ (hint_dom1.add hint_dom2), ?_⟩
    rw [hrew, integral_add hint_dom1 hint_dom2,
      integral_add ((integrable_const _).indicator hS₀) hint_dom1b,
      integral_indicator hS₀, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
      integral_const_mul]
    have hp0 := hZ₀.prob_norm_gt_le hLpos τ a b
    have hp2 : ∫ ω, (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0) ∂P ≤
        M * (L : ℝ) ^ (-((4 + ε - (2 : ℕ)) * τ)) :=
      hZ₀.integral_norm_pow_indicator_gt_le hLpos a b (k := 2) (by omega)
    have hp4 : ∫ ω, (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 4 else 0) ∂P ≤
        M * (L : ℝ) ^ (-((4 + ε - (4 : ℕ)) * τ)) :=
      hZ₀.integral_norm_pow_indicator_gt_le hLpos a b (k := 4) (by omega)
    have he2 : -((4 + ε - (2 : ℕ)) * τ) = -(τ * (2 + ε)) := by push_cast; ring
    have he4 : -((4 + ε - (4 : ℕ)) * τ) = -(τ * ε) := by push_cast; ring
    rw [he2] at hp2; rw [he4] at hp4
    have h4term : (16 * (L : ℝ) ^ (4 * τ)) * P.real S₀ ≤ 16 * M * (L : ℝ) ^ (-(τ * ε)) := by
      calc
        (16 * (L : ℝ) ^ (4 * τ)) * P.real S₀
            ≤ (16 * (L : ℝ) ^ (4 * τ)) * (M * (L : ℝ) ^ (-(τ * (4 + ε)))) :=
              mul_le_mul_of_nonneg_left hp0 (by positivity)
        _ = 16 * M * ((L : ℝ) ^ (4 * τ) * (L : ℝ) ^ (-(τ * (4 + ε)))) := by ring
        _ = 16 * M * (L : ℝ) ^ (-(τ * ε)) := by
              rw [← Real.rpow_add hLpos]; congr 2; ring
    have h2term : (L : ℝ) ^ (2 * τ) *
        ∫ ω, (if (L : ℝ) ^ τ < ‖Z₀ a b ω‖ then ‖Z₀ a b ω‖ ^ 2 else 0) ∂P ≤
        M * (L : ℝ) ^ (-(τ * ε)) := by
      calc
        _ ≤ (L : ℝ) ^ (2 * τ) * (M * (L : ℝ) ^ (-(τ * (2 + ε)))) :=
              mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hLpos.le _)
        _ = M * ((L : ℝ) ^ (2 * τ) * (L : ℝ) ^ (-(τ * (2 + ε)))) := by ring
        _ = M * (L : ℝ) ^ (-(τ * ε)) := by
              rw [← Real.rpow_add hLpos]; congr 2; ring
    rw [measureReal_def] at h4term
    linarith
  obtain ⟨hint_b1, hb1_le⟩ := hbad_bound (hMom i)
  obtain ⟨hint_b2, hb2_le⟩ := hbad_bound (hMom j)
  have hcGood_le : cGood ≤ (4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4) * (L : ℝ) ^ (-(τ * ε)) := by
    have hpow_g : (L : ℝ) ^ (-(τ * (3 + ε))) * (L : ℝ) ^ (3 * τ) = (L : ℝ) ^ (-(τ * ε)) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    calc
      cGood ≤ ((M * (L : ℝ) ^ (-(τ * (3 + ε)))) * (2 + M) * (1 + M) ^ 2 +
            (M * (L : ℝ) ^ (-(τ * (3 + ε)))) * (2 + M)) * (L : ℝ) ^ (3 * τ) := by
          dsimp [cGood]; gcongr
      _ = (4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4) *
            ((L : ℝ) ^ (-(τ * (3 + ε))) * (L : ℝ) ^ (3 * τ)) := by ring
      _ = (4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4) * (L : ℝ) ^ (-(τ * ε)) := by rw [hpow_g]
  rw [← hcov0, ← integral_sub hint_ti hcov0_int]
  have hint_c1 : Integrable (fun ω ↦ cGood +
      (if (L : ℝ) ^ τ < ‖Zi ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
        (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 + ‖Zi ω‖ ^ 4 else 0)) P :=
    (integrable_const cGood).add hint_b1
  calc
    |∫ ω, (‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 - ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2) ∂P|
        ≤ ∫ ω, |‖Zti ω‖ ^ 2 * ‖Ztj ω‖ ^ 2 - ‖Zi ω‖ ^ 2 * ‖Zj ω‖ ^ 2| ∂P :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (cGood +
          (if (L : ℝ) ^ τ < ‖Zi ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
            (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 + ‖Zi ω‖ ^ 4 else 0) +
          (if (L : ℝ) ^ τ < ‖Zj ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
            (L : ℝ) ^ (2 * τ) * ‖Zj ω‖ ^ 2 + ‖Zj ω‖ ^ 4 else 0)) ∂P :=
          integral_mono (hint_ti.sub hcov0_int).abs (hint_c1.add hint_b2) hpt
    _ = cGood +
        (∫ ω, (if (L : ℝ) ^ τ < ‖Zi ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
          (L : ℝ) ^ (2 * τ) * ‖Zi ω‖ ^ 2 + ‖Zi ω‖ ^ 4 else 0) ∂P) +
        (∫ ω, (if (L : ℝ) ^ τ < ‖Zj ω‖ then 16 * (L : ℝ) ^ (4 * τ) +
          (L : ℝ) ^ (2 * τ) * ‖Zj ω‖ ^ 2 + ‖Zj ω‖ ^ 4 else 0) ∂P) := by
          rw [integral_add hint_c1 hint_b2,
            integral_add (integrable_const cGood) hint_b1,
            integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ ≤ (4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4) * (L : ℝ) ^ (-(τ * ε)) +
          18 * M * (L : ℝ) ^ (-(τ * ε)) + 18 * M * (L : ℝ) ^ (-(τ * ε)) := by linarith
    _ = Cconst * (L : ℝ) ^ (-(τ * ε)) := by dsimp [Cconst]; ring

end TruncatedCrossCov

end Papers.arxiv_2112_13728
