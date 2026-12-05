module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dai, Xiaotong Shen, Wei Pan, "Two-level
   monotonic multistage recommender systems", arXiv:2110.06116 (v1),
   https://arxiv.org/abs/2110.06116, DOI: https://doi.org/10.1214/21-EJS1924. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.LocalRademacher
public import PaperLib.Probability.EmpiricalProcess.PointwiseSeparableBousquet
public import PaperLib.Statistics.Classification.MarginLoss
public import Papers.arxiv_2110_06116.LatentModel

/-!
# Truncated Surrogate Loss, Latent Empirical $L^2$ Bounds, and Shell Rademacher Bound

This module formalizes the truncated multistage surrogate loss $L_B$, population truncated cost
$l_B$, Assumptions A (conversion) and B (variance property), the latent-factor empirical $L^2$
Lipschitz estimates, the dyadic complexity-excess partition shells $A_{uv}, A_{u0}$, and Lemma 4
from Section 4 and Appendix B of Ben Dai, Xiaotong Shen, and Wei Pan,
*Two-level monotonic multistage recommender systems* (`arXiv:2110.06116v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_06116.weightSum`, `Papers.arxiv_2110_06116.weightSqSum`
* `Papers.arxiv_2110_06116.truncObsSurrogateLoss`,
  `Papers.arxiv_2110_06116.truncPopulationSurrogateCost`
* `Papers.arxiv_2110_06116.AssumptionAConversion`,
  `Papers.arxiv_2110_06116.AssumptionBVariance`
* `Papers.arxiv_2110_06116.sum_stagePairs_latentPairScore_sub_sq_le`,
  `Papers.arxiv_2110_06116.truncObsSurrogateLoss_sub_sq_le`
* `Papers.arxiv_2110_06116.pairSampleMeasure`, `Papers.arxiv_2110_06116.excessContrast`,
  `Papers.arxiv_2110_06116.excessShell`, `Papers.arxiv_2110_06116.excessShellZero`,
  `Papers.arxiv_2110_06116.shellThreshold`, `Papers.arxiv_2110_06116.shellZeroThreshold`
* `Papers.arxiv_2110_06116.lemma_entropy_shell`,
  `Papers.arxiv_2110_06116.lemma_entropy_zero_shell`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Truncated loss $V_B, L_B, l_B$ and Assumptions A–B (Section 4, lines 482–500).
* Empirical $L^2$ latent-factor difference bounds `\eqref{eqn:diff}`, `\eqref{eqn:I1}`,
  `\eqref{eqn:I2}` (Appendix, lines 808–855).
* Lemma 4 (`\label{lem:entropy}`, lines 793–803, 866–872) — `lemma_entropy_shell`,
  `lemma_entropy_zero_shell`.

## Formalization Notes

See `Papers/arxiv_2110_06116/README.md` (`## Formalization Notes`) for missing
weight/Lipschitz/averaging factors in `\eqref{eqn:diff}` and the metric-entropy radius exponent in
Section 4 / Appendix B.
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory ProbabilityTheory BigOperators Real Set

/-! ### 1. Stage Weight Sums, Truncated Loss, and Assumptions A and B -/

/-- Sum of stage-pair weights $\sum_{0 \le t' < t \le T} w_{t't}$. -/
def weightSum {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) : ℝ :=
  ∑ p ∈ stagePairs T, w p.1 p.2

lemma weightSum_def {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) :
    weightSum w = ∑ p ∈ stagePairs T, w p.1 p.2 := by rfl

/-- Sum of squared stage-pair weights $\bar{w} = \sum_{0 \le t' < t \le T} w_{t't}^2$. -/
def weightSqSum {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) : ℝ :=
  ∑ p ∈ stagePairs T, w p.1 p.2 ^ 2

lemma weightSqSum_def {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) :
    weightSqSum w = ∑ p ∈ stagePairs T, w p.1 p.2 ^ 2 := by rfl

theorem weightSum_nonneg {T : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) : 0 ≤ weightSum w :=
  Finset.sum_nonneg hw

theorem weightSqSum_nonneg {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) : 0 ≤ weightSqSum w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem weightSqSum_le_weightSum_sq {T : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) : weightSqSum w ≤ weightSum w ^ 2 := by
  simpa [weightSqSum, weightSum] using
    Finset.sum_sq_le_sq_sum_of_nonneg hw

/-- Truncated multistage surrogate loss $L_B(\bff_{ij}, \bm{Z}_{ij})$ using
$V_B(u) = \min(V(u), B)$. -/
noncomputable def truncObsSurrogateLoss {T : ℕ} (V : ℝ → ℝ) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (fij : Fin (T + 1) → Fin (T + 1) → ℝ)
    (z : PairObservation T) : ℝ :=
  obsSurrogateLoss (Statistics.truncMarginLoss V B) w fij z

lemma truncObsSurrogateLoss_def {T : ℕ} (V : ℝ → ℝ) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (fij : Fin (T + 1) → Fin (T + 1) → ℝ)
    (z : PairObservation T) :
    truncObsSurrogateLoss V B w fij z =
      obsSurrogateLoss (Statistics.truncMarginLoss V B) w fij z := by rfl

/-- Truncated population multistage surrogate cost
$l_B(\bff) = (nm)^{-1} \sum_{i,j} \mathbb{E}_{ij}[L_B(\bff_{ij}, \bm{Z}_{ij})]$. -/
noncomputable def truncPopulationSurrogateCost {n m T : ℕ} (V : ℝ → ℝ) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) : ℝ :=
  populationSurrogateCost (Statistics.truncMarginLoss V B) w μ f

lemma truncPopulationSurrogateCost_def {n m T : ℕ} (V : ℝ → ℝ) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    (f : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ) :
    truncPopulationSurrogateCost V B w μ f =
      populationSurrogateCost (Statistics.truncMarginLoss V B) w μ f := by rfl

theorem truncObsSurrogateLoss_le_obsSurrogateLoss {T : ℕ} {V : ℝ → ℝ} {B : ℝ}
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    truncObsSurrogateLoss V B w fij z ≤ obsSurrogateLoss V w fij z := by
  simp only [truncObsSurrogateLoss_def, obsSurrogateLoss_def]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hw_nn : 0 ≤ w p.1 p.2 := hw p hp
  have hfac : 0 ≤ w p.1 p.2 * z.delta := mul_nonneg hw_nn z.delta_nonneg
  have hI : (0 : ℝ) ≤ if z.outcome p.1 = 1 then 1 else 0 := by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Statistics.truncMarginLoss_le_self _ _ _) hfac) hI

theorem truncObsSurrogateLoss_eq_of_le {T : ℕ} {V : ℝ → ℝ} {B : ℝ}
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (fij : Fin (T + 1) → Fin (T + 1) → ℝ)
    (hB : ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) → V (y * fij p.1 p.2) ≤ B)
    (z : PairObservation T) :
    truncObsSurrogateLoss V B w fij z = obsSurrogateLoss V w fij z := by
  simp only [truncObsSurrogateLoss_def, obsSurrogateLoss_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Statistics.truncMarginLoss_eq_self (hB p hp (z.outcome p.2) (z.outcome_eq_one_or_neg_one _))]

theorem truncObsSurrogateLoss_nonneg {T : ℕ} {V : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hV : ∀ u, 0 ≤ V u) {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    0 ≤ truncObsSurrogateLoss V B w fij z := by
  simp only [truncObsSurrogateLoss_def, obsSurrogateLoss_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hI : (0 : ℝ) ≤ if z.outcome p.1 = 1 then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw p hp) z.delta_nonneg)
    (Statistics.truncMarginLoss_nonneg hB hV _)) hI

theorem truncObsSurrogateLoss_le_bound {T : ℕ} {V : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hV : ∀ u, 0 ≤ V u) {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    truncObsSurrogateLoss V B w fij z ≤ B * weightSum w := by
  simp only [truncObsSurrogateLoss_def, obsSurrogateLoss_def, weightSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hw_nn : 0 ≤ w p.1 p.2 := hw p hp
  have hI_le : (if z.outcome p.1 = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hV_nn : 0 ≤ Statistics.truncMarginLoss V B (z.outcome p.2 * fij p.1 p.2) :=
    Statistics.truncMarginLoss_nonneg hB hV _
  calc w p.1 p.2 * z.delta * Statistics.truncMarginLoss V B (z.outcome p.2 * fij p.1 p.2) *
        (if z.outcome p.1 = 1 then 1 else 0)
      ≤ w p.1 p.2 * z.delta * Statistics.truncMarginLoss V B (z.outcome p.2 * fij p.1 p.2) * 1 :=
        mul_le_mul_of_nonneg_left hI_le (mul_nonneg (mul_nonneg hw_nn z.delta_nonneg) hV_nn)
    _ = (w p.1 p.2 * z.delta) * Statistics.truncMarginLoss V B (z.outcome p.2 * fij p.1 p.2) := by
        ring
    _ ≤ (w p.1 p.2 * z.delta) * B :=
        mul_le_mul_of_nonneg_left (Statistics.truncMarginLoss_le_bound _ _ _)
          (mul_nonneg hw_nn z.delta_nonneg)
    _ ≤ (w p.1 p.2 * 1) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.delta_le_one hw_nn) hB
    _ = B * w p.1 p.2 := by ring

theorem abs_sub_truncObsSurrogateLoss_le {T : ℕ} {V : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hV : ∀ u, 0 ≤ V u) {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (f₁ f₂ : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    |truncObsSurrogateLoss V B w f₁ z - truncObsSurrogateLoss V B w f₂ z| ≤ B * weightSum w := by
  have h1 := truncObsSurrogateLoss_nonneg hB hV hw f₁ z
  have h2 := truncObsSurrogateLoss_nonneg hB hV hw f₂ z
  have h3 := truncObsSurrogateLoss_le_bound hB hV hw f₁ z
  have h4 := truncObsSurrogateLoss_le_bound hB hV hw f₂ z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Assumption A (Conversion)** (`arXiv:2110.06116v1`, lines 490–494): truncated surrogate
excess risk controls classification regret via exponent $\alpha \ge 0$ and constant $c_1 > 0$. -/
def AssumptionAConversion {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (α c₁ : ℝ) : Prop :=
  0 ≤ α ∧ 0 < c₁ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ B →
      ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θ.IsNonneg →
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ ε →
          scoreMisclassError w μ (latentScoreFamily X θ) -
            scoreMisclassError w μ (latentScoreFamily X θBar) ≤ c₁ * ε ^ α

/-- **Assumption B (Variance property)** (`arXiv:2110.06116v1`, lines 496–500): truncated
surrogate excess bounds the average second moment of $L_B(\bff_{ij}, \bm{Z}_{ij}) -
L_B(\bar{\bff}_{ij}, \bm{Z}_{ij})$ via exponent $\mu_{\mathrm{var}} \in [0, 2]$ and $c_2 > 0$. -/
def AssumptionBVariance {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (μVar c₂ : ℝ) : Prop :=
  0 ≤ μVar ∧ μVar ≤ 2 ∧ 0 < c₂ ∧
    ∀ ε : ℝ, 0 ≤ ε →
      ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θ.IsNonneg →
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ ε →
          ((n * m : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                ∫ z, (truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z -
                  truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) z) ^ 2 ∂(μ i j) ≤
            c₂ * ε ^ μVar

theorem assumptionAConversion_iff {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} {B : ℝ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    {μ : Fin n → Fin m → Measure (PairObservation T)}
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}
    {α c₁ : ℝ} :
    AssumptionAConversion (K := K) V B w μ X θBar α c₁ ↔
      0 ≤ α ∧ 0 < c₁ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ B →
          ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θ.IsNonneg →
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ ε →
              scoreMisclassError w μ (latentScoreFamily X θ) -
                scoreMisclassError w μ (latentScoreFamily X θBar) ≤ c₁ * ε ^ α := Iff.rfl

theorem assumptionBVariance_iff {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} {B : ℝ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    {μ : Fin n → Fin m → Measure (PairObservation T)}
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}
    {μVar c₂ : ℝ} :
    AssumptionBVariance (K := K) V B w μ X θBar μVar c₂ ↔
      0 ≤ μVar ∧ μVar ≤ 2 ∧ 0 < c₂ ∧
        ∀ ε : ℝ, 0 ≤ ε →
          ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θ.IsNonneg →
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ ε →
              ((n * m : ℕ) : ℝ)⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    ∫ z, (truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z -
                      truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) z) ^ 2 ∂(μ i j) ≤
                c₂ * ε ^ μVar := Iff.rfl

/-! ### 2. Latent-Factor Norm and Empirical $L^2$ Lipschitz Bounds -/

private lemma sq_sum_fin_le {N : ℕ} (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) f
  simpa using hcs

private lemma sum_linearCat_sq_le {p d K : ℕ} {catSize : Fin d → ℕ}
    (M : Matrix (Fin K) (Fin p) ℝ) (a : ∀ l : Fin d, Fin (catSize l) → Fin K → ℝ)
    (num : Fin p → ℝ) (hnum : ∀ c : Fin p, 0 ≤ num c ∧ num c ≤ 1)
    (cat : ∀ l : Fin d, Fin (catSize l)) :
    (∑ k : Fin K, (∑ c : Fin p, M k c * num c + ∑ l : Fin d, a l (cat l) k) ^ 2) ≤
      2 * ((p : ℝ) * (∑ k : Fin K, ∑ c : Fin p, M k c ^ 2) +
        (d : ℝ) * (∑ l : Fin d, ∑ h : Fin (catSize l), ∑ k : Fin K, a l h k ^ 2)) := by
  have h1 : ∀ k : Fin K, (∑ c : Fin p, M k c * num c) ^ 2 ≤ (p : ℝ) * ∑ c : Fin p, M k c ^ 2 :=
    fun k ↦ by
      refine (sq_sum_fin_le fun c ↦ M k c * num c).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (Nat.cast_nonneg p)
      rw [mul_pow]
      have hsq : num c ^ 2 ≤ 1 := by
        have h0 := (hnum c).1; have h1' := (hnum c).2; nlinarith
      exact mul_le_of_le_one_right (sq_nonneg _) hsq
  have h2 : ∀ k : Fin K, (∑ l : Fin d, a l (cat l) k) ^ 2 ≤
      (d : ℝ) * ∑ l : Fin d, ∑ h : Fin (catSize l), a l h k ^ 2 := fun k ↦ by
    refine (sq_sum_fin_le fun l ↦ a l (cat l) k).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg d)
    exact Finset.single_le_sum (fun h _ ↦ sq_nonneg (a l h k)) (Finset.mem_univ (cat l))
  have hterm : ∀ k : Fin K,
      (∑ c : Fin p, M k c * num c + ∑ l : Fin d, a l (cat l) k) ^ 2 ≤
        2 * ((p : ℝ) * ∑ c : Fin p, M k c ^ 2 +
          (d : ℝ) * ∑ l : Fin d, ∑ h : Fin (catSize l), a l h k ^ 2) := fun k ↦ by
    have hadd : (∑ c : Fin p, M k c * num c + ∑ l : Fin d, a l (cat l) k) ^ 2 ≤
        2 * ((∑ c : Fin p, M k c * num c) ^ 2 + (∑ l : Fin d, a l (cat l) k) ^ 2) := by
      linarith [sq_nonneg ((∑ c : Fin p, M k c * num c) - (∑ l : Fin d, a l (cat l) k))]
    linarith [h1 k, h2 k]
  calc (∑ k : Fin K, (∑ c : Fin p, M k c * num c + ∑ l : Fin d, a l (cat l) k) ^ 2)
      ≤ ∑ k : Fin K, 2 * ((p : ℝ) * ∑ c : Fin p, M k c ^ 2 +
          (d : ℝ) * ∑ l : Fin d, ∑ h : Fin (catSize l), a l h k ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ((p : ℝ) * (∑ k : Fin K, ∑ c : Fin p, M k c ^ 2) +
          (d : ℝ) * (∑ l : Fin d, ∑ h : Fin (catSize l), ∑ k : Fin K, a l h k ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        have hswap1 :
            (∑ k : Fin K, ∑ l : Fin d, ∑ h : Fin (catSize l), a l h k ^ 2) =
              ∑ l : Fin d, ∑ k : Fin K, ∑ h : Fin (catSize l), a l h k ^ 2 :=
          Finset.sum_comm
        rw [hswap1]
        congr 3
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm (f := fun k h ↦ a l h k ^ 2)

theorem sum_userLatentVec_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {u : UserCovariates p₁ d₁ nCat} (hu : u.IsUnitScaled) :
    (∑ k : Fin K, userLatentVec θ u k ^ 2) ≤
      2 * (p₁ + d₁ : ℝ) *
        ((∑ k : Fin K, ∑ c : Fin p₁, θ.userMat k c ^ 2) +
          (∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K, θ.userCat l h k ^ 2)) := by
  have h := sum_linearCat_sq_le θ.userMat θ.userCat u.num
    (UserCovariates.isUnitScaled_iff.mp hu) u.cat
  have hA_nn : 0 ≤ ∑ k : Fin K, ∑ c : Fin p₁, θ.userMat k c ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_nn : 0 ≤ ∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K, θ.userCat l h k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  have hsum_eq : (∑ k : Fin K, userLatentVec θ u k ^ 2) =
      ∑ k : Fin K, (∑ c : Fin p₁, θ.userMat k c * u.num c +
        ∑ l : Fin d₁, θ.userCat l (u.cat l) k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ by rw [userLatentVec_apply]
  rw [hsum_eq]
  nlinarith

theorem sum_userLatentVec_sub_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {u : UserCovariates p₁ d₁ nCat} (hu : u.IsUnitScaled) :
    (∑ k : Fin K, (userLatentVec θ₁ u k - userLatentVec θ₂ u k) ^ 2) ≤
      2 * (p₁ + d₁ : ℝ) *
        ((∑ k : Fin K, ∑ c : Fin p₁, (θ₁.userMat k c - θ₂.userMat k c) ^ 2) +
          (∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K,
            (θ₁.userCat l h k - θ₂.userCat l h k) ^ 2)) := by
  have h := sum_linearCat_sq_le (θ₁.userMat - θ₂.userMat)
    (fun l h k ↦ θ₁.userCat l h k - θ₂.userCat l h k)
    u.num (UserCovariates.isUnitScaled_iff.mp hu) u.cat
  have hA_nn : 0 ≤ ∑ k : Fin K, ∑ c : Fin p₁, (θ₁.userMat k c - θ₂.userMat k c) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_nn : 0 ≤ ∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K,
      (θ₁.userCat l h k - θ₂.userCat l h k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  have hsum_eq : (∑ k : Fin K, (userLatentVec θ₁ u k - userLatentVec θ₂ u k) ^ 2) =
      ∑ k : Fin K, (∑ c : Fin p₁, (θ₁.userMat - θ₂.userMat) k c * u.num c +
        ∑ l : Fin d₁, (θ₁.userCat l (u.cat l) k - θ₂.userCat l (u.cat l) k)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [userLatentVec_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring_nf
  rw [hsum_eq]
  have hp : (∑ k : Fin K, ∑ c : Fin p₁, (θ₁.userMat - θ₂.userMat) k c ^ 2) =
      ∑ k : Fin K, ∑ c : Fin p₁, (θ₁.userMat k c - θ₂.userMat k c) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by rfl
  rw [hp] at h
  nlinarith

theorem sum_itemLatentVec_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {v : ItemCovariates p₂ d₂ mCat} (hv : v.IsUnitScaled) :
    (∑ k : Fin K, itemLatentVec θ v k ^ 2) ≤
      2 * (p₂ + d₂ : ℝ) *
        ((∑ k : Fin K, ∑ c : Fin p₂, θ.itemMat k c ^ 2) +
          (∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K, θ.itemCat l h k ^ 2)) := by
  have h := sum_linearCat_sq_le θ.itemMat θ.itemCat v.num
    (ItemCovariates.isUnitScaled_iff.mp hv) v.cat
  have hB_nn : 0 ≤ ∑ k : Fin K, ∑ c : Fin p₂, θ.itemMat k c ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K, θ.itemCat l h k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  have hsum_eq : (∑ k : Fin K, itemLatentVec θ v k ^ 2) =
      ∑ k : Fin K, (∑ c : Fin p₂, θ.itemMat k c * v.num c +
        ∑ l : Fin d₂, θ.itemCat l (v.cat l) k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ by rw [itemLatentVec_apply]
  rw [hsum_eq]
  nlinarith

theorem sum_itemLatentVec_sub_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {v : ItemCovariates p₂ d₂ mCat} (hv : v.IsUnitScaled) :
    (∑ k : Fin K, (itemLatentVec θ₁ v k - itemLatentVec θ₂ v k) ^ 2) ≤
      2 * (p₂ + d₂ : ℝ) *
        ((∑ k : Fin K, ∑ c : Fin p₂, (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2) +
          (∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K,
            (θ₁.itemCat l h k - θ₂.itemCat l h k) ^ 2)) := by
  have h := sum_linearCat_sq_le (θ₁.itemMat - θ₂.itemMat)
    (fun l h k ↦ θ₁.itemCat l h k - θ₂.itemCat l h k)
    v.num (ItemCovariates.isUnitScaled_iff.mp hv) v.cat
  have hB_nn : 0 ≤ ∑ k : Fin K, ∑ c : Fin p₂, (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K,
      (θ₁.itemCat l h k - θ₂.itemCat l h k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  have hsum_eq : (∑ k : Fin K, (itemLatentVec θ₁ v k - itemLatentVec θ₂ v k) ^ 2) =
      ∑ k : Fin K, (∑ c : Fin p₂, (θ₁.itemMat - θ₂.itemMat) k c * v.num c +
        ∑ l : Fin d₂, (θ₁.itemCat l (v.cat l) k - θ₂.itemCat l (v.cat l) k)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [itemLatentVec_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring_nf
  rw [hsum_eq]
  have hp : (∑ k : Fin K, ∑ c : Fin p₂, (θ₁.itemMat - θ₂.itemMat) k c ^ 2) =
      ∑ k : Fin K, ∑ c : Fin p₂, (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by rfl
  rw [hp] at h
  nlinarith

theorem sum_stageFactorVec_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (t' t : Fin (T + 1)) :
    (∑ k : Fin K, stageFactorVec θ t' t k ^ 2) ≤
      2 * ((K : ℝ) + (T : ℝ) * ∑ r : Fin T, ∑ k : Fin K, θ.stageVec r k ^ 2) := by
  have hterm : ∀ k : Fin K, stageFactorVec θ t' t k ^ 2 ≤
      2 * (1 + (T : ℝ) * ∑ r : Fin T, θ.stageVec r k ^ 2) := fun k ↦ by
    rw [stageFactorVec_apply]
    let g : Fin T → ℝ := fun r ↦ if t' ≤ r.castSucc ∧ r.succ ≤ t then θ.stageVec r k else 0
    have hsq : (1 - ∑ r : Fin T, g r) ^ 2 ≤ 2 * (1 + (∑ r : Fin T, g r) ^ 2) := by
      nlinarith [sq_nonneg (1 + ∑ r : Fin T, g r)]
    have hg : (∑ r : Fin T, g r) ^ 2 ≤ (T : ℝ) * ∑ r : Fin T, θ.stageVec r k ^ 2 := by
      refine (sq_sum_fin_le g).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ ↦ ?_) (Nat.cast_nonneg T))
      dsimp only [g]
      split_ifs <;> simp [sq_nonneg]
    linarith
  calc (∑ k : Fin K, stageFactorVec θ t' t k ^ 2)
      ≤ ∑ k : Fin K, 2 * (1 + (T : ℝ) * ∑ r : Fin T, θ.stageVec r k ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ((K : ℝ) + (T : ℝ) * ∑ r : Fin T, ∑ k : Fin K, θ.stageVec r k ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k r ↦ θ.stageVec r k ^ 2)]

theorem sum_stageFactorVec_sub_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (t' t : Fin (T + 1)) :
    (∑ k : Fin K, (stageFactorVec θ₁ t' t k - stageFactorVec θ₂ t' t k) ^ 2) ≤
      (T : ℝ) * ∑ r : Fin T, ∑ k : Fin K, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 := by
  have hterm : ∀ k : Fin K, (stageFactorVec θ₁ t' t k - stageFactorVec θ₂ t' t k) ^ 2 ≤
      (T : ℝ) * ∑ r : Fin T, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 := fun k ↦ by
    let g : Fin T → ℝ := fun r ↦
      if t' ≤ r.castSucc ∧ r.succ ≤ t then θ₂.stageVec r k - θ₁.stageVec r k else 0
    have hdiff : stageFactorVec θ₁ t' t k - stageFactorVec θ₂ t' t k = ∑ r : Fin T, g r := by
      simp only [stageFactorVec_apply, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, g]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    rw [hdiff]
    refine (sq_sum_fin_le g).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ ↦ ?_) (Nat.cast_nonneg T))
    dsimp only [g]
    split_ifs
    · have : (θ₂.stageVec r k - θ₁.stageVec r k) ^ 2 = (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 := by
        ring
      rw [this]
    · simp [sq_nonneg]
  calc (∑ k : Fin K, (stageFactorVec θ₁ t' t k - stageFactorVec θ₂ t' t k) ^ 2)
      ≤ ∑ k : Fin K, (T : ℝ) * ∑ r : Fin T, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (T : ℝ) * ∑ r : Fin T, ∑ k : Fin K, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 := by
        rw [← Finset.mul_sum,
          Finset.sum_comm (f := fun k r ↦ (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2)]

private lemma sq_sum_triple_le {K : ℕ} (x y z : Fin K → ℝ) :
    (∑ k : Fin K, x k * y k * z k) ^ 2 ≤
      (∑ k : Fin K, x k ^ 2) * (∑ k : Fin K, y k ^ 2) * (∑ k : Fin K, z k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ x k * y k) z
  have hprod : (∑ k : Fin K, (x k * y k) ^ 2) ≤
      (∑ k : Fin K, x k ^ 2) * (∑ k : Fin K, y k ^ 2) := by
    calc (∑ k : Fin K, (x k * y k) ^ 2)
        = ∑ k : Fin K, x k ^ 2 * y k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin K, x k ^ 2 * ∑ j : Fin K, y j ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ k)) (sq_nonneg _)
      _ = (∑ k : Fin K, x k ^ 2) * (∑ j : Fin K, y j ^ 2) := by rw [← Finset.sum_mul]
  have hz_nn : 0 ≤ ∑ k : Fin K, z k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right hprod hz_nn)

theorem latentPairScore_sub_sq_le {p₁ p₂ d₁ d₂ T K : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K}
    {x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat} (hx : x.IsUnitScaled)
    {Rsq : ℝ} (hRsq₁ : paramSqNorm θ₁ ≤ Rsq) (hRsq₂ : paramSqNorm θ₂ ≤ Rsq)
    (t' t : Fin (T + 1)) :
    (latentPairScore θ₁ x t' t - latentPairScore θ₂ x t' t) ^ 2 ≤
      32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
        ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
          paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 := by
  let u₁ := userLatentVec θ₁ x.user
  let u₂ := userLatentVec θ₂ x.user
  let v₁ := itemLatentVec θ₁ x.item
  let v₂ := itemLatentVec θ₂ x.item
  let q₁ := stageFactorVec θ₁ t' t
  let q₂ := stageFactorVec θ₂ t' t
  let S₁ : ℝ := ∑ k : Fin K, u₁ k * v₁ k * (q₁ k - q₂ k)
  let S₂ : ℝ := ∑ k : Fin K, (u₁ k - u₂ k) * v₁ k * q₂ k
  let S₃ : ℝ := ∑ k : Fin K, u₂ k * (v₁ k - v₂ k) * q₂ k
  have hsplit : latentPairScore θ₁ x t' t - latentPairScore θ₂ x t' t = S₁ + (S₂ + S₃) := by
    rw [latentPairScore_eq_sum_stageFactorVec, latentPairScore_eq_sum_stageFactorVec]
    simp only [S₁, S₂, S₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsq3 : (S₁ + (S₂ + S₃)) ^ 2 ≤ 2 * S₁ ^ 2 + 4 * S₂ ^ 2 + 4 * S₃ ^ 2 := by
    have h1 : (S₁ + (S₂ + S₃)) ^ 2 ≤ 2 * S₁ ^ 2 + 2 * (S₂ + S₃) ^ 2 := by
      linarith [sq_nonneg (S₁ - (S₂ + S₃))]
    have h2 : (S₂ + S₃) ^ 2 ≤ 2 * S₂ ^ 2 + 2 * S₃ ^ 2 := by
      linarith [sq_nonneg (S₂ - S₃)]
    linarith
  have hRsq_nn : 0 ≤ Rsq := (paramSqNorm_nonneg θ₁).trans hRsq₁
  have hparam₁ : ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K,
      paramSqNorm θ ≤ Rsq →
      (∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) ≤ Rsq :=
    fun θ hθ ↦ by
      have hB : 0 ≤ ∑ k, ∑ c, θ.itemMat k c ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb : 0 ≤ ∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _
      have hq : 0 ≤ ∑ r, ∑ k, θ.stageVec r k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [paramSqNorm_def, regPenalty_def, one_mul, one_mul, one_mul] at hθ
      linarith
  have hparam₂ : ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K,
      paramSqNorm θ ≤ Rsq →
      (∑ k, ∑ c, θ.itemMat k c ^ 2) + (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2) ≤ Rsq :=
    fun θ hθ ↦ by
      have hA : 0 ≤ ∑ k, ∑ c, θ.userMat k c ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha : 0 ≤ ∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _
      have hq : 0 ≤ ∑ r, ∑ k, θ.stageVec r k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [paramSqNorm_def, regPenalty_def, one_mul, one_mul, one_mul] at hθ
      linarith
  have hparam_q : (∑ r : Fin T, ∑ k : Fin K, θ₂.stageVec r k ^ 2) ≤ Rsq := by
    rw [paramSqNorm_def, regPenalty_def, one_mul, one_mul, one_mul] at hRsq₂
    have hA : 0 ≤ ∑ k, ∑ c, θ₂.userMat k c ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha : 0 ≤ ∑ l, ∑ h, ∑ k, θ₂.userCat l h k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _
    have hB : 0 ≤ ∑ k, ∑ c, θ₂.itemMat k c ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ ∑ l, ∑ h, ∑ k, θ₂.itemCat l h k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _
    linarith
  have hxu : x.user.IsUnitScaled := (PairCovariates.isUnitScaled_iff.mp hx).1
  have hxv : x.item.IsUnitScaled := (PairCovariates.isUnitScaled_iff.mp hx).2
  have hu₁ : (∑ k : Fin K, u₁ k ^ 2) ≤ 2 * (p₁ + d₁ : ℝ) * Rsq :=
    (sum_userLatentVec_sq_le θ₁ hxu).trans
      (mul_le_mul_of_nonneg_left (hparam₁ θ₁ hRsq₁) (by positivity))
  have hu₂ : (∑ k : Fin K, u₂ k ^ 2) ≤ 2 * (p₁ + d₁ : ℝ) * Rsq :=
    (sum_userLatentVec_sq_le θ₂ hxu).trans
      (mul_le_mul_of_nonneg_left (hparam₁ θ₂ hRsq₂) (by positivity))
  have hv₁ : (∑ k : Fin K, v₁ k ^ 2) ≤ 2 * (p₂ + d₂ : ℝ) * Rsq :=
    (sum_itemLatentVec_sq_le θ₁ hxv).trans
      (mul_le_mul_of_nonneg_left (hparam₂ θ₁ hRsq₁) (by positivity))
  have hq₂ : (∑ k : Fin K, q₂ k ^ 2) ≤ 2 * ((K : ℝ) + (T : ℝ) * Rsq) :=
    (sum_stageFactorVec_sq_le θ₂ t' t).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hparam_q (Nat.cast_nonneg T)) (K : ℝ))
        (by norm_num))
  let du : ℝ := (∑ k, ∑ c, (θ₁.userMat k c - θ₂.userMat k c) ^ 2) +
    (∑ l, ∑ h, ∑ k, (θ₁.userCat l h k - θ₂.userCat l h k) ^ 2)
  let dv : ℝ := (∑ k, ∑ c, (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2) +
    (∑ l, ∑ h, ∑ k, (θ₁.itemCat l h k - θ₂.itemCat l h k) ^ 2)
  let dq : ℝ := ∑ r, ∑ k, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2
  have hdist : ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 = du + dv + dq := by
    rw [norm_paramEuclideanEquiv_sub_sq]; simp only [du, dv, dq]; ring
  have hdu_nn : 0 ≤ du := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
  have hdv_nn : 0 ≤ dv := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
  have hdq_nn : 0 ≤ dq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₁ : S₁ ^ 2 ≤ (2 * (p₁ + d₁ : ℝ) * Rsq) * (2 * (p₂ + d₂ : ℝ) * Rsq) * ((T : ℝ) * dq) := by
    refine (sq_sum_triple_le u₁ v₁ (fun k ↦ q₁ k - q₂ k)).trans ?_
    refine mul_le_mul (mul_le_mul hu₁ hv₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)) (sum_stageFactorVec_sub_sq_le θ₁ θ₂ t' t)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hS₂ : S₂ ^ 2 ≤
      (2 * (p₁ + d₁ : ℝ) * du) * (2 * (p₂ + d₂ : ℝ) * Rsq) * (2 * ((K : ℝ) + (T : ℝ) * Rsq)) := by
    refine (sq_sum_triple_le (fun k ↦ u₁ k - u₂ k) v₁ q₂).trans ?_
    refine mul_le_mul (mul_le_mul (sum_userLatentVec_sub_sq_le θ₁ θ₂ hxu) hv₁
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) hq₂
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hS₃ : S₃ ^ 2 ≤
      (2 * (p₁ + d₁ : ℝ) * Rsq) * (2 * (p₂ + d₂ : ℝ) * dv) * (2 * ((K : ℝ) + (T : ℝ) * Rsq)) := by
    refine (sq_sum_triple_le u₂ (fun k ↦ v₁ k - v₂ k) q₂).trans ?_
    refine mul_le_mul (mul_le_mul hu₂ (sum_itemLatentVec_sub_sq_le θ₁ θ₂ hxv)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) hq₂
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hκprod : (p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ) ≤ (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 := by
    have hpd₁ : (p₁ + d₁ : ℝ) ≤ p₁ + p₂ + d₁ + d₂ := by linarith
    have hpd₂ : (p₂ + d₂ : ℝ) ≤ p₁ + p₂ + d₁ + d₂ := by linarith
    calc (p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)
        ≤ (p₁ + p₂ + d₁ + d₂ : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) :=
          mul_le_mul hpd₁ hpd₂ (by positivity) (by positivity)
      _ = (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 := by ring
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hTR_le : (T : ℝ) * Rsq ≤ (T : ℝ) * Rsq + (K : ℝ) := by linarith
  have hκprod_nn : 0 ≤ (p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ) := by positivity
  have h8 : 8 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) ≤ 32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 := by
    linarith [hκprod, hκprod_nn]
  have h32 : 32 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) ≤ 32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 := by
    linarith [hκprod]
  have h1' : 2 * S₁ ^ 2 ≤
      32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) * dq := by
    have hS₁' : 2 * S₁ ^ 2 ≤ 8 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq) * dq :=
      (mul_le_mul_of_nonneg_left hS₁ (by norm_num)).trans_eq (by ring)
    have hcoeff : 8 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq) ≤
        32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h8 hRsq_nn) hTR_le (by positivity) (by positivity)
    exact hS₁'.trans (mul_le_mul_of_nonneg_right hcoeff hdq_nn)
  have h2' : 4 * S₂ ^ 2 ≤
      32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) * du := by
    have hS₂' : 4 * S₂ ^ 2 ≤
        32 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) * du :=
      (mul_le_mul_of_nonneg_left hS₂ (by norm_num)).trans_eq (by ring)
    have hcoeff : 32 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) ≤
        32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hRsq_nn) (by positivity)
    exact hS₂'.trans (mul_le_mul_of_nonneg_right hcoeff hdu_nn)
  have h3' : 4 * S₃ ^ 2 ≤
      32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) * dv := by
    have hS₃' : 4 * S₃ ^ 2 ≤
        32 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) * dv :=
      (mul_le_mul_of_nonneg_left hS₃ (by norm_num)).trans_eq (by ring)
    have hcoeff : 32 * ((p₁ + d₁ : ℝ) * (p₂ + d₂ : ℝ)) * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) ≤
        32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hRsq_nn) (by positivity)
    exact hS₃'.trans (mul_le_mul_of_nonneg_right hcoeff hdv_nn)
  rw [hsplit, hdist]
  linarith

theorem sum_stagePairs_latentPairScore_sub_sq_le {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K}
    {x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat} (hx : x.IsUnitScaled)
    {Rsq : ℝ} (hRsq₁ : paramSqNorm θ₁ ≤ Rsq) (hRsq₂ : paramSqNorm θ₂ ≤ Rsq) :
    (∑ p ∈ stagePairs T, (latentPairScore θ₁ x p.1 p.2 - latentPairScore θ₂ x p.1 p.2) ^ 2) ≤
      32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
        ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
          paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 := by
  have hcard : (stagePairs T).card ≤ T ^ 2 := by
    rw [card_stagePairs]
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hcardR : ((stagePairs T).card : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hcard
  have hRsq_nn : 0 ≤ Rsq := (paramSqNorm_nonneg θ₁).trans hRsq₁
  have hrhs_nn : 0 ≤ 32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
      ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
        paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 := by positivity
  calc (∑ p ∈ stagePairs T, (latentPairScore θ₁ x p.1 p.2 - latentPairScore θ₂ x p.1 p.2) ^ 2)
      ≤ ∑ _p ∈ stagePairs T,
          32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
            ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
              paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ latentPairScore_sub_sq_le hx hRsq₁ hRsq₂ p.1 p.2
    _ = ((stagePairs T).card : ℝ) *
          (32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
            ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
              paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T : ℝ) ^ 2 *
          (32 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
            ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
              paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcardR hrhs_nn
    _ = 32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) *
          ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
            paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 := by ring

theorem truncObsSurrogateLoss_sub_sq_le {T : ℕ} {V : ℝ → ℝ} {L_V : NNReal}
    (hLip : LipschitzWith L_V V) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (f₁ f₂ : Fin (T + 1) → Fin (T + 1) → ℝ) (z : PairObservation T) :
    (truncObsSurrogateLoss V B w f₁ z - truncObsSurrogateLoss V B w f₂ z) ^ 2 ≤
      weightSqSum w * (L_V : ℝ) ^ 2 *
        ∑ p ∈ stagePairs T, (f₁ p.1 p.2 - f₂ p.1 p.2) ^ 2 := by
  let g : Fin (T + 1) × Fin (T + 1) → ℝ := fun p ↦
    z.delta * (if z.outcome p.1 = 1 then 1 else 0) *
      (Statistics.truncMarginLoss V B (z.outcome p.2 * f₁ p.1 p.2) -
        Statistics.truncMarginLoss V B (z.outcome p.2 * f₂ p.1 p.2))
  have hdiff : truncObsSurrogateLoss V B w f₁ z - truncObsSurrogateLoss V B w f₂ z =
      ∑ p ∈ stagePairs T, w p.1 p.2 * g p := by
    simp only [truncObsSurrogateLoss_def, obsSurrogateLoss_def, ← Finset.sum_sub_distrib, g]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (stagePairs T) (fun p ↦ w p.1 p.2) g
  have hLipB := Statistics.lipschitzWith_truncMarginLoss hLip B
  have hg : ∀ p, g p ^ 2 ≤ (L_V : ℝ) ^ 2 * (f₁ p.1 p.2 - f₂ p.1 p.2) ^ 2 := fun p ↦ by
    dsimp only [g]
    have hd_abs : |z.delta| ≤ 1 := by
      rw [abs_of_nonneg z.delta_nonneg]; exact z.delta_le_one
    have hI_abs : |(if z.outcome p.1 = 1 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hVB := hLipB.dist_le_mul (z.outcome p.2 * f₁ p.1 p.2) (z.outcome p.2 * f₂ p.1 p.2)
    rw [Real.dist_eq, Real.dist_eq] at hVB
    have harg : |z.outcome p.2 * f₁ p.1 p.2 - z.outcome p.2 * f₂ p.1 p.2| =
        |f₁ p.1 p.2 - f₂ p.1 p.2| := by
      rw [← mul_sub, abs_mul, z.abs_outcome, one_mul]
    rw [harg] at hVB
    have hgp : |g p| ≤ (L_V : ℝ) * |f₁ p.1 p.2 - f₂ p.1 p.2| := by
      calc |g p|
          = |z.delta| * |(if z.outcome p.1 = 1 then (1 : ℝ) else 0)| *
              |Statistics.truncMarginLoss V B (z.outcome p.2 * f₁ p.1 p.2) -
                Statistics.truncMarginLoss V B (z.outcome p.2 * f₂ p.1 p.2)| := by
            simp only [g, abs_mul]
        _ ≤ 1 * 1 * ((L_V : ℝ) * |f₁ p.1 p.2 - f₂ p.1 p.2|) := by
            refine mul_le_mul (mul_le_mul hd_abs hI_abs (abs_nonneg _) zero_le_one) hVB
              (abs_nonneg _) (by norm_num)
        _ = (L_V : ℝ) * |f₁ p.1 p.2 - f₂ p.1 p.2| := by ring
    calc g p ^ 2 = |g p| ^ 2 := (sq_abs _).symm
      _ ≤ ((L_V : ℝ) * |f₁ p.1 p.2 - f₂ p.1 p.2|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hgp 2
      _ = (L_V : ℝ) ^ 2 * (f₁ p.1 p.2 - f₂ p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]
  rw [hdiff]
  calc (∑ p ∈ stagePairs T, w p.1 p.2 * g p) ^ 2
      ≤ (∑ p ∈ stagePairs T, w p.1 p.2 ^ 2) * (∑ p ∈ stagePairs T, g p ^ 2) := hcs
    _ ≤ weightSqSum w * ∑ p ∈ stagePairs T, (L_V : ℝ) ^ 2 * (f₁ p.1 p.2 - f₂ p.1 p.2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hg p) (weightSqSum_nonneg w)
    _ = weightSqSum w * (L_V : ℝ) ^ 2 *
          ∑ p ∈ stagePairs T, (f₁ p.1 p.2 - f₂ p.1 p.2) ^ 2 := by
        rw [← Finset.mul_sum]; ring

end Papers.arxiv_2110_06116
