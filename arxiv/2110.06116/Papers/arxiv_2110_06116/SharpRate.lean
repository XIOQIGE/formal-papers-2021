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

public import Papers.arxiv_2110_06116.ShellEntropy

/-!
# Sharpened Shell Entropy Bounds and Global Minimizer Existence

This module provides the sharpened rate condition matching `\eqref{thm:rate}` across all
variance exponents $\mu_{\mathrm{var}} \in [0, 2]$, the corresponding shell Rademacher bounds
`lemma_entropy_shell_sharp` and `lemma_entropy_zero_shell_sharp`, continuity of the Euclidean
excess contrast, and existence of global minimizers for the regularized empirical objective
`\eqref{model}` from Section 4 and Appendix B of Ben Dai, Xiaotong Shen, and Wei Pan,
*Two-level monotonic multistage recommender systems* (`arXiv:2110.06116v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_06116.SharpRateCondition`
* `Papers.arxiv_2110_06116.lemma_entropy_shell_sharp`,
  `Papers.arxiv_2110_06116.lemma_entropy_zero_shell_sharp`
* `Papers.arxiv_2110_06116.exists_globalMinimizer_empiricalRegLoss`,
  `Papers.arxiv_2110_06116.continuous_euclidExcessContrast`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Regularized empirical minimization `\label{model}` (lines 315–328).
* Lemma 4 (`\label{lem:entropy}`, lines 793–803, 866–872) and Theorem 1 rate `\label{thm:rate}`
  (lines 515–521).
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory ProbabilityTheory BigOperators Real Set
open scoped Papers.arxiv_2110_06116

/-! ### 1. Sharpened Rate Condition and Shell Rademacher Bounds -/

/-- Explicit rate condition matching `\eqref{thm:rate}` across all variance exponents
$\mu_{\mathrm{var}} \in [0, 2]$. -/
def SharpRateCondition (n m p₁ p₂ d₁ d₂ T K : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (L_V : NNReal) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μVar c₂ lam JBar epsSq : ℝ) : Prop :=
  let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
  let N : ℝ := ((n * m : ℕ) : ℝ)
  let M_loss : ℝ := B * weightSum w
  let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
    (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar * √((T : ℝ) * JBar + (K : ℝ)))
  let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
  let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
  2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤ epsSq ∧
  2 * (83360 * M_loss * 4 * d * Γ₀ / N) ≤ epsSq ∧
  83360 * M_loss * √(4 * d * Γ₀ / N) ≤ 1 ∧
  83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N)) ≤
    (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) ∧
  83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 ∧
  83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N)) ≤ 1

theorem SharpRateCondition_def (n m p₁ p₂ d₁ d₂ T K : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (L_V : NNReal) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μVar c₂ lam JBar epsSq : ℝ) :
    SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar epsSq ↔
      let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
      let N : ℝ := ((n * m : ℕ) : ℝ)
      let M_loss : ℝ := B * weightSum w
      let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar * √((T : ℝ) * JBar + (K : ℝ)))
      let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
      let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤
        epsSq ∧
      2 * (83360 * M_loss * 4 * d * Γ₀ / N) ≤ epsSq ∧
      83360 * M_loss * √(4 * d * Γ₀ / N) ≤ 1 ∧
      83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) ∧
      83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 ∧
      83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 := by rfl

theorem lemma_entropy_shell_sharp {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    {epsSq : ℝ} (heps : 0 < epsSq)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShell (K := K) V B w μ X θBar epsSq JBar u v) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      shellThreshold epsSq lam JBar u v := by
  exact lemma_entropy_shell hn hm hK hLip hV_nn hB hw hw_pos μ hX hθBar hBvar hlam hJBar_ge heps
    heps_rate hu hv

theorem lemma_entropy_zero_shell_sharp {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    {epsSq : ℝ} (heps : 0 < epsSq)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    {u : ℕ} (hu : 1 ≤ u) :
    4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShellZero (K := K) V B w μ X θBar epsSq JBar u) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      shellZeroThreshold epsSq u := by
  exact lemma_entropy_zero_shell hn hm hK hLip hV_nn hB hw hw_pos μ hX hθBar hBvar hlam hJBar_ge
    heps heps_rate hu

/-! ### 2. Global Minimizer Existence and Contrast Continuity -/

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_of_proj_sq_le {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (proj : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K → ℝ)
    (hsq : ∀ θ₁ θ₂, (proj θ₁ - proj θ₂) ^ 2 ≤
      ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
        paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      proj ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y)) := by
  let e := paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ⟨ε, hε, fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := Real.sqrt_le_sqrt (hsq (e.symm y') (e.symm y))
  simp only [e, Equiv.apply_symm_apply, Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1.trans_lt (by simpa [dist_eq_norm] using hy')

private lemma continuous_userMat_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (k : Fin K) (c : Fin p₁) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y).userMat k c) := by
  refine continuous_of_proj_sq_le (fun θ ↦ θ.userMat k c) fun θ₁ θ₂ ↦ ?_
  rw [norm_paramEuclideanEquiv_sub_sq]
  have h1 : (θ₁.userMat k c - θ₂.userMat k c) ^ 2 ≤
      ∑ c' : Fin p₁, (θ₁.userMat k c' - θ₂.userMat k c') ^ 2 :=
    Finset.single_le_sum (f := fun c' ↦ (θ₁.userMat k c' - θ₂.userMat k c') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c' : Fin p₁, (θ₁.userMat k c' - θ₂.userMat k c') ^ 2 ≤
      ∑ k' : Fin K, ∑ c' : Fin p₁, (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ ∑ c' : Fin p₁, (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hB : 0 ≤ ∑ k', ∑ c', (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha : 0 ≤ (∑ l, ∑ h, ∑ k', (θ₁.userCat l h k' - θ₂.userCat l h k') ^ 2) +
      (∑ l, ∑ h, ∑ k', (θ₁.itemCat l h k' - θ₂.itemCat l h k') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq : 0 ≤ ∑ r, ∑ k', (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma continuous_itemMat_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (k : Fin K) (c : Fin p₂) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y).itemMat k c) := by
  refine continuous_of_proj_sq_le (fun θ ↦ θ.itemMat k c) fun θ₁ θ₂ ↦ ?_
  rw [norm_paramEuclideanEquiv_sub_sq]
  have h1 : (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2 ≤
      ∑ c' : Fin p₂, (θ₁.itemMat k c' - θ₂.itemMat k c') ^ 2 :=
    Finset.single_le_sum (f := fun c' ↦ (θ₁.itemMat k c' - θ₂.itemMat k c') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c' : Fin p₂, (θ₁.itemMat k c' - θ₂.itemMat k c') ^ 2 ≤
      ∑ k' : Fin K, ∑ c' : Fin p₂, (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ ∑ c' : Fin p₂, (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hA : 0 ≤ ∑ k', ∑ c', (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha : 0 ≤ (∑ l, ∑ h, ∑ k', (θ₁.userCat l h k' - θ₂.userCat l h k') ^ 2) +
      (∑ l, ∑ h, ∑ k', (θ₁.itemCat l h k' - θ₂.itemCat l h k') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq : 0 ≤ ∑ r, ∑ k', (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma continuous_userCat_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (l : Fin d₁) (h : Fin (nCat l)) (k : Fin K) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y).userCat l h k) := by
  refine continuous_of_proj_sq_le (fun θ ↦ θ.userCat l h k) fun θ₁ θ₂ ↦ ?_
  rw [norm_paramEuclideanEquiv_sub_sq]
  have h1 : (θ₁.userCat l h k - θ₂.userCat l h k) ^ 2 ≤
      ∑ k' : Fin K, (θ₁.userCat l h k' - θ₂.userCat l h k') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ (θ₁.userCat l h k' - θ₂.userCat l h k') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k' : Fin K, (θ₁.userCat l h k' - θ₂.userCat l h k') ^ 2 ≤
      ∑ h' : Fin (nCat l), ∑ k' : Fin K, (θ₁.userCat l h' k' - θ₂.userCat l h' k') ^ 2 :=
    Finset.single_le_sum
      (f := fun h' ↦ ∑ k' : Fin K, (θ₁.userCat l h' k' - θ₂.userCat l h' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)
  have h3 : ∑ h' : Fin (nCat l), ∑ k' : Fin K, (θ₁.userCat l h' k' - θ₂.userCat l h' k') ^ 2 ≤
      ∑ l' : Fin d₁, ∑ h' : Fin (nCat l'), ∑ k' : Fin K,
        (θ₁.userCat l' h' k' - θ₂.userCat l' h' k') ^ 2 :=
    Finset.single_le_sum (f := fun l' ↦ ∑ h' : Fin (nCat l'), ∑ k' : Fin K,
        (θ₁.userCat l' h' k' - θ₂.userCat l' h' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  have hAB : 0 ≤ (∑ k', ∑ c', (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2) +
      (∑ k', ∑ c', (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hb : 0 ≤ ∑ l', ∑ h', ∑ k', (θ₁.itemCat l' h' k' - θ₂.itemCat l' h' k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq : 0 ≤ ∑ r, ∑ k', (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma continuous_itemCat_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (l : Fin d₂) (h : Fin (mCat l)) (k : Fin K) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y).itemCat l h k) := by
  refine continuous_of_proj_sq_le (fun θ ↦ θ.itemCat l h k) fun θ₁ θ₂ ↦ ?_
  rw [norm_paramEuclideanEquiv_sub_sq]
  have h1 : (θ₁.itemCat l h k - θ₂.itemCat l h k) ^ 2 ≤
      ∑ k' : Fin K, (θ₁.itemCat l h k' - θ₂.itemCat l h k') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ (θ₁.itemCat l h k' - θ₂.itemCat l h k') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k' : Fin K, (θ₁.itemCat l h k' - θ₂.itemCat l h k') ^ 2 ≤
      ∑ h' : Fin (mCat l), ∑ k' : Fin K, (θ₁.itemCat l h' k' - θ₂.itemCat l h' k') ^ 2 :=
    Finset.single_le_sum
      (f := fun h' ↦ ∑ k' : Fin K, (θ₁.itemCat l h' k' - θ₂.itemCat l h' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)
  have h3 : ∑ h' : Fin (mCat l), ∑ k' : Fin K, (θ₁.itemCat l h' k' - θ₂.itemCat l h' k') ^ 2 ≤
      ∑ l' : Fin d₂, ∑ h' : Fin (mCat l'), ∑ k' : Fin K,
        (θ₁.itemCat l' h' k' - θ₂.itemCat l' h' k') ^ 2 :=
    Finset.single_le_sum (f := fun l' ↦ ∑ h' : Fin (mCat l'), ∑ k' : Fin K,
        (θ₁.itemCat l' h' k' - θ₂.itemCat l' h' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  have hAB : 0 ≤ (∑ k', ∑ c', (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2) +
      (∑ k', ∑ c', (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ha : 0 ≤ ∑ l', ∑ h', ∑ k', (θ₁.userCat l' h' k' - θ₂.userCat l' h' k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq : 0 ≤ ∑ r, ∑ k', (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma continuous_stageVec_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (r : Fin T) (k : Fin K) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y).stageVec r k) := by
  refine continuous_of_proj_sq_le (fun θ ↦ θ.stageVec r k) fun θ₁ θ₂ ↦ ?_
  rw [norm_paramEuclideanEquiv_sub_sq]
  have h1 : (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2 ≤
      ∑ k' : Fin K, (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k' : Fin K, (θ₁.stageVec r k' - θ₂.stageVec r k') ^ 2 ≤
      ∑ r' : Fin T, ∑ k' : Fin K, (θ₁.stageVec r' k' - θ₂.stageVec r' k') ^ 2 :=
    Finset.single_le_sum (f := fun r' ↦ ∑ k' : Fin K, (θ₁.stageVec r' k' - θ₂.stageVec r' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
  have hAB : 0 ≤ (∑ k', ∑ c', (θ₁.userMat k' c' - θ₂.userMat k' c') ^ 2) +
      (∑ k', ∑ c', (θ₁.itemMat k' c' - θ₂.itemMat k' c') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hab : 0 ≤ (∑ l', ∑ h', ∑ k', (θ₁.userCat l' h' k' - θ₂.userCat l' h' k') ^ 2) +
      (∑ l', ∑ h', ∑ k', (θ₁.itemCat l' h' k' - θ₂.itemCat l' h' k') ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma continuous_latentPairScore_euclid {p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      latentPairScore ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y) x t' t) := by
  have hu : ∀ k : Fin K, Continuous (fun y ↦
      userLatentVec ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y) x.user k) :=
    fun k ↦ by
      simp_rw [userLatentVec_apply]
      exact (continuous_finset_sum_real _ fun c _ ↦
        (continuous_userMat_euclid k c).mul continuous_const).add
        (continuous_finset_sum_real _ fun l _ ↦ continuous_userCat_euclid l (x.user.cat l) k)
  have hv : ∀ k : Fin K, Continuous (fun y ↦
      itemLatentVec ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y) x.item k) :=
    fun k ↦ by
      simp_rw [itemLatentVec_apply]
      exact (continuous_finset_sum_real _ fun c _ ↦
        (continuous_itemMat_euclid k c).mul continuous_const).add
        (continuous_finset_sum_real _ fun l _ ↦ continuous_itemCat_euclid l (x.item.cat l) k)
  have hq : ∀ k : Fin K, Continuous (fun y ↦
      stageFactorVec ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y) t' t k) :=
    fun k ↦ by
      simp_rw [stageFactorVec_apply]
      refine continuous_const.sub (continuous_finset_sum_real _ fun r _ ↦ ?_)
      by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t
      · simp only [hr, and_self, ↓reduceIte]
        exact continuous_stageVec_euclid r k
      · simp only [hr, ↓reduceIte]; exact continuous_const
  simp_rw [latentPairScore_eq_sum_stageFactorVec]
  exact continuous_finset_sum_real _ fun k _ ↦ ((hu k).mul (hv k)).mul (hq k)

/-- Existence of a global minimizer of the regularized multistage empirical objective
`\eqref{model}` over the nonnegative latent parameter cone $\Theta_K^+$. -/
theorem exists_globalMinimizer_empiricalRegLoss {n m p₁ p₂ d₁ d₂ T K : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ u, 0 ≤ V u)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    {lam₁ lam₂ lam₃ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T) :
    ∃ θHat : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θHat.IsNonneg ∧
      ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K, θ.IsNonneg →
        empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θHat ≤
          empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θ := by
  let E := EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))
  let e := paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K
  let lamMin : ℝ := min lam₁ (min lam₂ lam₃)
  have hlamMin : 0 < lamMin := lt_min hlam₁ (lt_min hlam₂ hlam₃)
  let θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K := 0
  let M0 : ℝ := empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θ₀
  let R : ℝ := √(max (M0 / lamMin) 0)
  let S : Set E := {y | (e.symm y).IsNonneg} ∩ Metric.closedBall 0 R
  have hclosed_nonneg : IsClosed {y : E | (e.symm y).IsNonneg} := by
    have hset : {y : E | (e.symm y).IsNonneg} =
        (⋂ (k : Fin K) (c : Fin p₁), {y : E | 0 ≤ (e.symm y).userMat k c}) ∩
        (⋂ (k : Fin K) (c : Fin p₂), {y : E | 0 ≤ (e.symm y).itemMat k c}) ∩
        (⋂ (l : Fin d₁) (h : Fin (nCat l)) (k : Fin K), {y : E | 0 ≤ (e.symm y).userCat l h k}) ∩
        (⋂ (l : Fin d₂) (h : Fin (mCat l)) (k : Fin K), {y : E | 0 ≤ (e.symm y).itemCat l h k}) ∩
        (⋂ (r : Fin T) (k : Fin K), {y : E | 0 ≤ (e.symm y).stageVec r k}) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        LatentFactorParams.isNonneg_iff]
      tauto
    rw [hset]
    refine (((((isClosed_iInter fun k ↦ isClosed_iInter fun c ↦
      isClosed_le continuous_const (continuous_userMat_euclid k c)).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun c ↦
        isClosed_le continuous_const (continuous_itemMat_euclid k c))).inter
      (isClosed_iInter fun l ↦ isClosed_iInter fun h ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (continuous_userCat_euclid l h k))).inter
      (isClosed_iInter fun l ↦ isClosed_iInter fun h ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (continuous_itemCat_euclid l h k))).inter
      (isClosed_iInter fun r ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (continuous_stageVec_euclid r k)))
  have hS_compact : IsCompact S :=
    isCompact_closedBall (0 : E) R |>.of_isClosed_subset
      (hclosed_nonneg.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have h0_mem : (0 : E) ∈ S := by
    refine ⟨?_, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
    have hsymm0 : e.symm (0 : E) = θ₀ := by apply e.injective; simp [e, θ₀]
    change (e.symm 0).IsNonneg
    rw [hsymm0]
    exact LatentFactorParams.isNonneg_zero
  have hcont_loss : Continuous (fun y : E ↦ empiricalRegLoss V w lam₁ lam₂ lam₃ X Z (e.symm y))
    := by
    simp only [empiricalRegLoss_def, regPenalty_def]
    refine Continuous.add ?_ ?_
    · refine continuous_const.mul (continuous_finset_sum_real _ fun p _ ↦
        continuous_finset_sum_real _ fun ij _ ↦ continuous_const.mul ?_)
      exact hV_cont.comp (continuous_const.mul
        (continuous_latentPairScore_euclid (X ij.1 ij.2) p.1 p.2))
    · refine Continuous.add (Continuous.add ?_ ?_) ?_
      · exact continuous_const.mul (Continuous.add
          (continuous_finset_sum_real _ fun k _ ↦ continuous_finset_sum_real _ fun c _ ↦
            (continuous_userMat_euclid k c).pow 2)
          (continuous_finset_sum_real _ fun k _ ↦ continuous_finset_sum_real _ fun c _ ↦
            (continuous_itemMat_euclid k c).pow 2))
      · exact continuous_const.mul (Continuous.add
          (continuous_finset_sum_real _ fun l _ ↦ continuous_finset_sum_real _ fun h _ ↦
            continuous_finset_sum_real _ fun k _ ↦
              (continuous_userCat_euclid l h k).pow 2)
          (continuous_finset_sum_real _ fun l _ ↦ continuous_finset_sum_real _ fun h _ ↦
            continuous_finset_sum_real _ fun k _ ↦
              (continuous_itemCat_euclid l h k).pow 2))
      · exact continuous_const.mul (continuous_finset_sum_real _ fun r _ ↦
          continuous_finset_sum_real _ fun k _ ↦ (continuous_stageVec_euclid r k).pow 2)
  obtain ⟨yHat, hyHat_mem, hyHat_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0_mem⟩ hcont_loss.continuousOn
  refine ⟨e.symm yHat, hyHat_mem.1, fun θ hθ ↦ ?_⟩
  rcases le_total (empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θ) M0 with hle | hgt
  · have hy_mem : e θ ∈ S := by
      refine ⟨by simpa [e] using hθ, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hreg_le : lamMin * paramSqNorm θ ≤ regPenalty lam₁ lam₂ lam₃ θ := by
        simp only [paramSqNorm_def, regPenalty_def, one_mul]
        have hA : 0 ≤ (∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2) :=
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have ha : 0 ≤ (∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
            (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2) :=
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hq : 0 ≤ ∑ r, ∑ k, θ.stageVec r k ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : lamMin ≤ lam₁ := min_le_left _ _
        have h2 : lamMin ≤ lam₂ := (min_le_right _ _).trans (min_le_left _ _)
        have h3 : lamMin ≤ lam₃ := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith
      have hdata_nn : 0 ≤ ((n * m : ℕ) : ℝ)⁻¹ * (∑ p ∈ stagePairs T,
          ∑ ij ∈ positiveIndexSet Z p.1, w p.1 p.2 * V ((Z ij.1 ij.2).outcome p.2 *
            latentPairScore θ (X ij.1 ij.2) p.1 p.2)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw p hp) (hV_nn _))
      have hnorm_sq : ‖e θ‖ ^ 2 ≤ max (M0 / lamMin) 0 := by
        rw [norm_paramEuclideanEquiv_sq]
        rw [empiricalRegLoss_def] at hle
        have : lamMin * paramSqNorm θ ≤ M0 := by linarith
        exact ((le_div_iff₀' hlamMin).mpr this).trans (le_max_left _ _)
      calc ‖e θ‖ = √(‖e θ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ R := Real.sqrt_le_sqrt hnorm_sq
    simpa [e] using hyHat_min hy_mem
  · have hsymm0 : e.symm (0 : E) = θ₀ := by apply e.injective; simp [e, θ₀]
    have h0_le : empiricalRegLoss V w lam₁ lam₂ lam₃ X Z (e.symm yHat) ≤ M0 := by
      simpa [hsymm0, M0] using hyHat_min h0_mem
    exact h0_le.trans hgt

theorem continuous_euclidExcessContrast {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} (hV_cont : Continuous V) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (s : PairSample n m T) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) ↦
      euclidExcessContrast V B w X θBar y s) := by
  simp only [euclidExcessContrast_def, excessContrast_def, truncObsSurrogateLoss_def,
    obsSurrogateLoss_def, latentScoreFamily_apply]
  refine continuous_const.sub (continuous_finset_sum_real _ fun p _ ↦ ?_)
  exact (continuous_const.mul ((Statistics.continuous_truncMarginLoss hV_cont B).comp
    (continuous_const.mul (continuous_latentPairScore_euclid (X s.1.1 s.1.2) p.1 p.2)))).mul
    continuous_const

end Papers.arxiv_2110_06116
