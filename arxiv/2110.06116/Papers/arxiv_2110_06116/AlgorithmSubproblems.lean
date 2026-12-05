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
public import PaperLib.Optimization.FirstOrder.CyclicBlockDescent
public import PaperLib.Statistics.Classification.MarginLoss
public import Papers.arxiv_2110_06116.LatentModel

/-!
# Hinge-Loss Slack Reformulation and User Block Convex Subproblems

This module formalizes the slack-variable hinge-loss quadratic program equivalence and the user
numerical/categorical block subproblems (Equations (13)–(15)) from Section 3 of Ben Dai, Xiaotong
Shen, and Wei Pan, *Two-level monotonic multistage recommender systems* (`arXiv:2110.06116v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.sum_mul_hingeLoss_eq_sInf_slack`,
  `Papers.arxiv_2110_06116.isLeast_empiricalRegLoss_hingeLoss_slack`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_hingeLoss_eq_sInf_slack`
* `Papers.arxiv_2110_06116.userKronFeature`,
  `Papers.arxiv_2110_06116.latentPairScore_with_userMat`,
  `Papers.arxiv_2110_06116.userMatSubproblemObj`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_with_userMat_eq`,
  `Papers.arxiv_2110_06116.userMatSubproblemObj_strongConvex_ineq`,
  `Papers.arxiv_2110_06116.strictConvexOn_userMatSubproblemObj`
* `Papers.arxiv_2110_06116.userCatSingleObj`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_with_userCat_eq_sum`,
  `Papers.arxiv_2110_06116.userCat_decoupling`,
  `Papers.arxiv_2110_06116.userCatSingleObj_strongConvex_ineq`,
  `Papers.arxiv_2110_06116.strongConvexOn_userCatSingleObj`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Slack-variable hinge reformulation (Section 3, lines 369–379) —
  `sum_mul_hingeLoss_eq_sInf_slack`, `isLeast_empiricalRegLoss_hingeLoss_slack`,
  `empiricalRegLoss_hingeLoss_eq_sInf_slack`.
* `\label{opt:user_A}` (lines 380–387) — `userKronFeature`, `latentPairScore_with_userMat`,
  `userMatSubproblemObj`, `empiricalRegLoss_with_userMat_eq`,
  `userMatSubproblemObj_strongConvex_ineq`, `strictConvexOn_userMatSubproblemObj`.
* `\label{opt:user_all}` and `\label{opt:user_indv}` (lines 390–402) — `userCatSingleObj`,
  `empiricalRegLoss_with_userCat_eq_sum`, `userCat_decoupling`, `strongConvexOn_userCatSingleObj`.

## Formalization Notes

See `Papers/arxiv_2110_06116/README.md` (`## Formalization Notes`) for typographical index
corrections in `\eqref{opt:user_A}` (`(13)`).
-/

public section

namespace Papers.arxiv_2110_06116

open BigOperators Matrix

/-! ### 1. Slack-Variable Hinge-Loss Reformulation -/

/-- Exact slack-variable reformulation of a nonnegative-weighted finite sum of hinge losses
$\sum_{i \in s} w_i \max(0, 1 - m_i) = \inf \{\sum_{i \in s} w_i \xi_i : \xi_i \ge 0,\
\xi_i \ge 1 - m_i\}$. -/
theorem sum_mul_hingeLoss_eq_sInf_slack {ι : Type*} (s : Finset ι) {w margin : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * Optimization.hingeLoss (margin i)) =
      sInf {v : ℝ | ∃ ξ : ι → ℝ,
        (∀ i ∈ s, 0 ≤ ξ i ∧ 1 - margin i ≤ ξ i) ∧ v = ∑ i ∈ s, w i * ξ i} := by
  let S : Set ℝ := {v : ℝ | ∃ ξ : ι → ℝ,
    (∀ i ∈ s, 0 ≤ ξ i ∧ 1 - margin i ≤ ξ i) ∧ v = ∑ i ∈ s, w i * ξ i}
  have hmem : (∑ i ∈ s, w i * Optimization.hingeLoss (margin i)) ∈ S := by
    refine ⟨fun i ↦ Optimization.hingeLoss (margin i), fun i _ ↦ ?_, rfl⟩
    refine ⟨Optimization.hingeLoss_nonneg (margin i), ?_⟩
    dsimp only
    rw [Optimization.hingeLoss_def]
    exact le_max_right 0 (1 - margin i)
  have hlb : ∀ v ∈ S, (∑ i ∈ s, w i * Optimization.hingeLoss (margin i)) ≤ v := by
    rintro v ⟨ξ, hξ, rfl⟩
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [Optimization.hingeLoss_def]
    exact max_le (hξ i hi).1 (hξ i hi).2
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Slack-variable quadratic-program attainment (`IsLeast`) for the hinge-loss regularized
empirical objective $\tilde{l}_{nm}(\theta)$. -/
theorem isLeast_empiricalRegLoss_hingeLoss_slack {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    IsLeast
      {v : ℝ | ∃ ξ : Fin (T + 1) → Fin (T + 1) → Fin n → Fin m → ℝ,
        (∀ p ∈ stagePairs T, ∀ ij ∈ positiveIndexSet Z p.1,
          0 ≤ ξ p.1 p.2 ij.1 ij.2 ∧
            1 - (Z ij.1 ij.2).outcome p.2 * latentPairScore θ (X ij.1 ij.2) p.1 p.2 ≤
              ξ p.1 p.2 ij.1 ij.2) ∧
        v = ((n * m : ℕ) : ℝ)⁻¹ *
          (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
            w p.1 p.2 * ξ p.1 p.2 ij.1 ij.2) + regPenalty lam₁ lam₂ lam₃ θ}
      (empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z θ) := by
  refine ⟨⟨fun t' t i j ↦ Optimization.hingeLoss
      ((Z i j).outcome t * latentPairScore θ (X i j) t' t),
    fun p _ ij _ ↦ ⟨Optimization.hingeLoss_nonneg _, ?_⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [Optimization.hingeLoss_def]
    exact le_max_right 0 _
  · rw [empiricalRegLoss_def]
  · rintro v ⟨ξ, hξ, rfl⟩
    rw [empiricalRegLoss_def]
    have hinv : (0 : ℝ) ≤ ((n * m : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hinv) le_rfl
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun ij hij ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw p hp)
    rw [Optimization.hingeLoss_def]
    exact max_le (hξ p hp ij hij).1 (hξ p hp ij hij).2

/-- Exact slack-variable quadratic-program equality for `empiricalRegLoss
Optimization.hingeLoss`. -/
theorem empiricalRegLoss_hingeLoss_eq_sInf_slack {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z θ =
      sInf {v : ℝ | ∃ ξ : Fin (T + 1) → Fin (T + 1) → Fin n → Fin m → ℝ,
        (∀ p ∈ stagePairs T, ∀ ij ∈ positiveIndexSet Z p.1,
          0 ≤ ξ p.1 p.2 ij.1 ij.2 ∧
            1 - (Z ij.1 ij.2).outcome p.2 * latentPairScore θ (X ij.1 ij.2) p.1 p.2 ≤
              ξ p.1 p.2 ij.1 ij.2) ∧
        v = ((n * m : ℕ) : ℝ)⁻¹ *
          (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
            w p.1 p.2 * ξ p.1 p.2 ij.1 ij.2) + regPenalty lam₁ lam₂ lam₃ θ} :=
  (isLeast_empiricalRegLoss_hingeLoss_slack w hw lam₁ lam₂ lam₃ X Z θ).csInf_eq.symm


/-! ### 2. Convexity and Strong Convexity Helpers for Block Objectives -/

lemma convexOn_const_mul_hingeLoss_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {c : ℝ} (hc : 0 ≤ c) {L : E → ℝ}
    (hL : ∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • u + b • v) = a * L u + b * L v) :
    ConvexOn ℝ C (fun u ↦ c * Optimization.hingeLoss (L u)) := by
  refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [hL u hu v hv a b ha hb hab]
  have hconv := Optimization.convexOn_hingeLoss.2 (Set.mem_univ (L u))
    (Set.mem_univ (L v)) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc
    c * Optimization.hingeLoss (a * L u + b * L v)
        ≤ c * (a * Optimization.hingeLoss (L u) + b * Optimization.hingeLoss (L v)) :=
      mul_le_mul_of_nonneg_left hconv hc
    _ = a * (c * Optimization.hingeLoss (L u)) + b * (c * Optimization.hingeLoss (L v)) := by ring

lemma convexOn_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ C (f i)) :
    ConvexOn ℝ C (fun u ↦ ∑ i ∈ s, f i u) := by
  refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [smul_eq_mul] using (hf i hi).2 hu hv ha hb hab

lemma convexOn_add_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {m : ℝ} {f g : E → ℝ} (hf : ConvexOn ℝ C f) (hg : StrongConvexOn C m g) :
    StrongConvexOn C m (fun u ↦ f u + g u) := by
  refine ⟨hf.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hu hv ha hb hab
  have h2 := hg.2 hu hv ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

lemma strongConvexOn_sum_sq_pi {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : Convex ℝ C) {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn C (2 * lam) (fun u : ι → ℝ ↦ lam * ∑ i : ι, u i ^ 2) := by
  refine ⟨hC, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  have hnorm_le : ‖u - v‖ ^ 2 ≤ ∑ i : ι, (u i - v i) ^ 2 := by
    have hle : ‖u - v‖ ≤ Real.sqrt (∑ i : ι, (u i - v i) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j - v j)) (Finset.mem_univ i))
    calc
      ‖u - v‖ ^ 2 ≤ (Real.sqrt (∑ i : ι, (u i - v i) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ∑ i : ι, (u i - v i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hid :
      (1 - b) * (lam * ∑ i : ι, u i ^ 2) + b * (lam * ∑ i : ι, v i ^ 2) -
          (1 - b) * b * (2 * lam / 2 * ∑ i : ι, (u i - v i) ^ 2) -
          lam * ∑ i : ι, ((1 - b) * u i + b * v i) ^ 2 = 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ring
  have hmul_nonneg : 0 ≤ (1 - b) * b * (2 * lam / 2) := by positivity
  have hquad :
      (1 - b) * b * (2 * lam / 2) * ‖u - v‖ ^ 2 ≤
        (1 - b) * b * (2 * lam / 2 * ∑ i : ι, (u i - v i) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hnorm_le hmul_nonneg
    linarith
  linarith

lemma frobenius_strongConvex_sum_sq_matrix {K p : ℕ}
    {A B : Matrix (Fin K) (Fin p) ℝ} {lam a b : ℝ} (hab : a + b = 1) :
    lam * ∑ k : Fin K, ∑ c : Fin p, (a • A + b • B) k c ^ 2 =
      a * (lam * ∑ k : Fin K, ∑ c : Fin p, A k c ^ 2) +
        b * (lam * ∑ k : Fin K, ∑ c : Fin p, B k c ^ 2) -
        a * b * (lam * ∑ k : Fin K, ∑ c : Fin p, (A k c - B k c) ^ 2) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

lemma strictConvexOn_of_frobenius_strongConvex {K p : ℕ}
    {C : Set (Matrix (Fin K) (Fin p) ℝ)} (hC : Convex ℝ C)
    {f : Matrix (Fin K) (Fin p) ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ ⦃A⦄, A ∈ C → ∀ ⦃B⦄, B ∈ C → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • A + b • B) ≤ a * f A + b * f B -
        a * b * (lam * ∑ k : Fin K, ∑ c : Fin p, (A k c - B k c) ^ 2)) :
    StrictConvexOn ℝ C f := by
  refine ⟨hC, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  have hdiff : ∃ k : Fin K, ∃ c : Fin p, A k c ≠ B k c := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext fun k c ↦ hall k c)
  obtain ⟨k₀, c₀, hkc⟩ := hdiff
  have hterm_pos : 0 < (A k₀ c₀ - B k₀ c₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hkc)
  have hsum_pos : 0 < ∑ k : Fin K, ∑ c : Fin p, (A k c - B k c) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      ((Finset.single_le_sum (fun c _ ↦ sq_nonneg (A k₀ c - B k₀ c)) (Finset.mem_univ c₀)).trans
        (Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A k c - B k c))
          (Finset.mem_univ k₀)))
  have hsub_pos : 0 < a * b * (lam * ∑ k : Fin K, ∑ c : Fin p, (A k c - B k c) ^ 2) := by
    positivity
  have hle := hf hA hB ha.le hb.le hab
  simp only [smul_eq_mul]
  linarith


lemma hingeSum_matrix_strongConvex_ineq {K p : ℕ} {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂) {w : ι₁ → ℝ} (hw : ∀ i ∈ s₁, 0 ≤ w i)
    (feat : ι₁ → ι₂ → Fin p → Fin K → ℝ) (bias : ι₁ → ι₂ → ℝ) (y : ι₁ → ι₂ → ℝ)
    {scale lam : ℝ} (hscale : 0 ≤ scale)
    {A B : Matrix (Fin K) (Fin p) ℝ} (hA : ∀ k c, 0 ≤ A k c) (hB : ∀ k c, 0 ≤ B k c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let obj : Matrix (Fin K) (Fin p) ℝ → ℝ := fun M ↦
      scale * (∑ i ∈ s₁, ∑ j ∈ s₂ i, w i * Optimization.hingeLoss
        (y i j * ((∑ c : Fin p, ∑ k : Fin K, M k c * feat i j c k) + bias i j))) +
        lam * (∑ k : Fin K, ∑ c : Fin p, M k c ^ 2)
    obj (a • A + b • B) ≤
      a * obj A + b * obj B -
        a * b * (lam * ∑ k : Fin K, ∑ c : Fin p, (A k c - B k c) ^ 2) := by
  let C : Set (Matrix (Fin K) (Fin p) ℝ) := {M | ∀ k c, 0 ≤ M k c}
  have hC : Convex ℝ C := fun M₁ hM₁ M₂ hM₂ u v hu hv _ k c ↦
    add_nonneg (mul_nonneg hu (hM₁ k c)) (mul_nonneg hv (hM₂ k c))
  have hloss : ConvexOn ℝ C (fun M ↦ scale * (∑ i ∈ s₁, ∑ j ∈ s₂ i, w i * Optimization.hingeLoss
      (y i j * ((∑ c : Fin p, ∑ k : Fin K, M k c * feat i j c k) + bias i j)))) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    refine convexOn_sum hC _ fun i hi ↦ convexOn_sum hC _ fun j _ ↦ ?_
    refine convexOn_const_mul_hingeLoss_of_affine hC (mul_nonneg hscale (hw i hi))
      fun M₁ _ M₂ _ u v _ _ huv ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    obtain rfl : u = 1 - v := eq_sub_of_add_eq huv
    have hsum :
        (∑ c : Fin p, ∑ k : Fin K, ((1 - v) * M₁ k c + v * M₂ k c) * feat i j c k) =
          (1 - v) * (∑ c : Fin p, ∑ k : Fin K, M₁ k c * feat i j c k) +
            v * (∑ c : Fin p, ∑ k : Fin K, M₂ k c * feat i j c k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  have hloss_ineq := hloss.2 hA hB ha hb hab
  have hquad := frobenius_strongConvex_sum_sq_matrix (A := A) (B := B) (lam := lam) hab
  simp only [smul_eq_mul] at hloss_ineq ⊢
  linarith

private lemma convexOn_hingeSum_pi {K : ℕ} {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂) {w : ι₁ → ℝ} (hw : ∀ i ∈ s₁, 0 ≤ w i)
    (feat : ι₁ → ι₂ → Fin K → ℝ) (bias : ι₁ → ι₂ → ℝ) (y : ι₁ → ι₂ → ℝ)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    ConvexOn ℝ {v : Fin K → ℝ | ∀ k, 0 ≤ v k}
      (fun v ↦ scale * (∑ i ∈ s₁, ∑ j ∈ s₂ i, w i * Optimization.hingeLoss
        (y i j * (v ⬝ᵥ feat i j + bias i j)))) := by
  have hC : Convex ℝ {v : Fin K → ℝ | ∀ k, 0 ≤ v k} := fun u hu v hv a b ha hb _ k ↦
    add_nonneg (mul_nonneg ha (hu k)) (mul_nonneg hb (hv k))
  simp_rw [Finset.mul_sum, ← mul_assoc]
  refine convexOn_sum hC _ fun i hi ↦ convexOn_sum hC _ fun j _ ↦ ?_
  refine convexOn_const_mul_hingeLoss_of_affine hC (mul_nonneg hscale (hw i hi))
    fun u _ v _ a b _ _ hab ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  have hsum :
      (∑ k : Fin K, ((1 - b) * u k + b * v k) * feat i j k) =
        (1 - b) * (∑ k : Fin K, u k * feat i j k) +
          b * (∑ k : Fin K, v k * feat i j k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

lemma strongConvexOn_hingeSum_pi_add_sq {K : ℕ} {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂) {w : ι₁ → ℝ} (hw : ∀ i ∈ s₁, 0 ≤ w i)
    (feat : ι₁ → ι₂ → Fin K → ℝ) (bias : ι₁ → ι₂ → ℝ) (y : ι₁ → ι₂ → ℝ)
    {scale lam : ℝ} (hscale : 0 ≤ scale) (hlam : 0 ≤ lam) :
    StrongConvexOn {v : Fin K → ℝ | ∀ k, 0 ≤ v k} (2 * lam)
      (fun v ↦ scale * (∑ i ∈ s₁, ∑ j ∈ s₂ i, w i * Optimization.hingeLoss
        (y i j * (v ⬝ᵥ feat i j + bias i j))) + lam * (∑ k : Fin K, v k ^ 2)) :=
  let hloss := convexOn_hingeSum_pi s₁ s₂ hw feat bias y hscale
  convexOn_add_strongConvexOn hloss (strongConvexOn_sum_sq_pi hloss.1 hlam)

lemma hingeSum_pi_strongConvex_ineq {K : ℕ} {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂) {w : ι₁ → ℝ} (hw : ∀ i ∈ s₁, 0 ≤ w i)
    (feat : ι₁ → ι₂ → Fin K → ℝ) (bias : ι₁ → ι₂ → ℝ) (y : ι₁ → ι₂ → ℝ)
    {scale lam : ℝ} (hscale : 0 ≤ scale)
    {u v : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let obj : (Fin K → ℝ) → ℝ := fun z ↦
      scale * (∑ i ∈ s₁, ∑ j ∈ s₂ i, w i * Optimization.hingeLoss
        (y i j * (z ⬝ᵥ feat i j + bias i j))) + lam * (∑ k : Fin K, z k ^ 2)
    obj (a • u + b • v) ≤
      a * obj u + b * obj v - a * b * (lam * ∑ k : Fin K, (u k - v k) ^ 2) := by
  have hloss := (convexOn_hingeSum_pi s₁ s₂ hw feat bias y hscale).2 hu hv ha hb hab
  have hquad : lam * ∑ k : Fin K, (a • u + b • v) k ^ 2 =
      a * (lam * ∑ k : Fin K, u k ^ 2) + b * (lam * ∑ k : Fin K, v k ^ 2) -
        a * b * (lam * ∑ k : Fin K, (u k - v k) ^ 2) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [smul_eq_mul] at hloss ⊢
  linarith

/-! ### 3. Block Subproblems (11)–(16) and Parallel Categorical Decomposition -/

/-- Kronecker-vectorized user feature $\bm{u}_i \otimes (b(\bm{v}_j, \bm{o}_j) \circ \bm{q}_{t't})$
appearing in the user numerical block subproblem. -/
def userKronFeature {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    Fin p₁ × Fin K → ℝ :=
  fun ck ↦ x.user.num ck.1 * (itemLatentVec θ x.item ck.2 * stageFactorVec θ t' t ck.2)

lemma userKronFeature_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    userKronFeature θ x t' t =
      fun ck ↦ x.user.num ck.1 * (itemLatentVec θ x.item ck.2 * stageFactorVec θ t' t ck.2) := by
  unfold userKronFeature; rfl

@[simp]
theorem userKronFeature_apply {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1))
    (ck : Fin p₁ × Fin K) :
    userKronFeature θ x t' t ck =
      x.user.num ck.1 * (itemLatentVec θ x.item ck.2 * stageFactorVec θ t' t ck.2) := by
  unfold userKronFeature; rfl

/-- Exact bilinear-to-inner-product identity for `latentPairScore` in the user numerical matrix
$\bm{A}$. -/
theorem latentPairScore_with_userMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (A : Matrix (Fin K) (Fin p₁) ℝ) (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (t' t : Fin (T + 1)) :
    latentPairScore {θ with userMat := A} x t' t =
      (∑ c : Fin p₁, ∑ k : Fin K, A k c * userKronFeature θ x t' t (c, k)) +
        (∑ l : Fin d₁, θ.userCat l (x.user.cat l)) ⬝ᵥ
          (fun k ↦ itemLatentVec θ x.item k * stageFactorVec θ t' t k) := by
  rw [latentPairScore_eq_sum_stageFactorVec]
  have hitem : itemLatentVec {θ with userMat := A} x.item = itemLatentVec θ x.item := by
    ext k; simp [itemLatentVec_apply]
  have hstage : stageFactorVec {θ with userMat := A} t' t = stageFactorVec θ t' t := by
    ext k; simp [stageFactorVec_apply]
  rw [hitem, hstage]
  simp only [userLatentVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, dotProduct,
    Finset.sum_apply, userKronFeature_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Convex block objective for the user numerical matrix $\bm{A}$ with remaining blocks fixed. -/
noncomputable def userMatSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (A : Matrix (Fin K) (Fin p₁) ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
      w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
        ((∑ c : Fin p₁, ∑ k : Fin K, A k c * userKronFeature θ (X ij.1 ij.2) p.1 p.2 (c, k)) +
          (∑ l : Fin d₁, θ.userCat l ((X ij.1 ij.2).user.cat l)) ⬝ᵥ
            (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k *
              stageFactorVec θ p.1 p.2 k)))) +
    lam₁ * (∑ k : Fin K, ∑ c : Fin p₁, A k c ^ 2)

/-- Exact decomposition of `empiricalRegLoss` along the $\bm{A}$-block into `userMatSubproblemObj`
plus an $\bm{A}$-independent constant. -/
theorem empiricalRegLoss_with_userMat_eq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (A : Matrix (Fin K) (Fin p₁) ℝ) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z {θ with userMat := A} =
      userMatSubproblemObj w lam₁ X Z θ A +
        (lam₁ * (∑ k, ∑ c, θ.itemMat k c ^ 2) +
          lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
            (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) +
          lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2)) := by
  rw [empiricalRegLoss_def, regPenalty_def]
  simp_rw [latentPairScore_with_userMat]
  dsimp only [userMatSubproblemObj]
  ring


/-- Frobenius-quadratic strong convexity inequality for `userMatSubproblemObj` with modulus
$2 \lambda_1$ on $\{\bm{A} \ge 0\}$. -/
theorem userMatSubproblemObj_strongConvex_ineq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ : ℝ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {A B : Matrix (Fin K) (Fin p₁) ℝ} (hA : ∀ k c, 0 ≤ A k c) (hB : ∀ k c, 0 ≤ B k c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    userMatSubproblemObj w lam₁ X Z θ (a • A + b • B) ≤
      a * userMatSubproblemObj w lam₁ X Z θ A + b * userMatSubproblemObj w lam₁ X Z θ B -
        a * b * (lam₁ * ∑ k : Fin K, ∑ c : Fin p₁, (A k c - B k c) ^ 2) :=
  hingeSum_matrix_strongConvex_ineq (stagePairs T) (fun p ↦ positiveIndexSet Z p.1)
    hw (fun p ij c k ↦ userKronFeature θ (X ij.1 ij.2) p.1 p.2 (c, k))
    (fun p ij ↦ (∑ l : Fin d₁, θ.userCat l ((X ij.1 ij.2).user.cat l)) ⬝ᵥ
      (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hA hB ha hb hab

/-- Strict convexity of `userMatSubproblemObj` on $\{\bm{A} \ge 0\}$ when $\lambda_1 > 0$. -/
theorem strictConvexOn_userMatSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    StrictConvexOn ℝ {A : Matrix (Fin K) (Fin p₁) ℝ | ∀ k c, 0 ≤ A k c}
      (userMatSubproblemObj w lam₁ X Z θ) := by
  have hC : Convex ℝ {A : Matrix (Fin K) (Fin p₁) ℝ | ∀ k c, 0 ≤ A k c} := by
    intro A hA B hB a b ha hb _ k c
    exact add_nonneg (mul_nonneg ha (hA k c)) (mul_nonneg hb (hB k c))
  exact strictConvexOn_of_frobenius_strongConvex hC hlam₁
    fun _ hA _ hB _ _ ha hb hab ↦ userMatSubproblemObj_strongConvex_ineq hw X Z θ hA hB ha hb hab

/-- Single-category user latent subproblem objective for $\bm{a}_{lh} \in \mathbb{R}^K$. -/
noncomputable def userCatSingleObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₂ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (h : Fin (nCat l)) (a_lh : Fin K → ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ stagePairs T,
      ∑ ij ∈ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).user.cat l = h),
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          (a_lh ⬝ᵥ (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k *
              stageFactorVec θ p.1 p.2 k) +
            (θ.userMat *ᵥ (X ij.1 ij.2).user.num +
              ∑ l' ∈ Finset.univ.erase l, θ.userCat l' ((X ij.1 ij.2).user.cat l')) ⬝ᵥ
              (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k *
                stageFactorVec θ p.1 p.2 k)))) +
    lam₂ * (∑ k : Fin K, a_lh k ^ 2)

private lemma latentPairScore_with_userCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (a_l : Fin (nCat l) → Fin K → ℝ)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    latentPairScore {θ with userCat := Function.update θ.userCat l a_l} x t' t =
      a_l (x.user.cat l) ⬝ᵥ (fun k ↦ itemLatentVec θ x.item k * stageFactorVec θ t' t k) +
        (θ.userMat *ᵥ x.user.num +
          ∑ l' ∈ Finset.univ.erase l, θ.userCat l' (x.user.cat l')) ⬝ᵥ
          (fun k ↦ itemLatentVec θ x.item k * stageFactorVec θ t' t k) := by
  rw [latentPairScore_eq_sum_stageFactorVec]
  have hitem : itemLatentVec {θ with userCat := Function.update θ.userCat l a_l} x.item =
      itemLatentVec θ x.item := by ext k; simp [itemLatentVec_apply]
  have hstage : stageFactorVec {θ with userCat := Function.update θ.userCat l a_l} t' t =
      stageFactorVec θ t' t := by ext k; simp [stageFactorVec_apply]
  rw [hitem, hstage]
  simp only [userLatentVec_apply, dotProduct, Pi.add_apply, Finset.sum_apply, mulVec]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcat :
      (∑ l' : Fin d₁, Function.update θ.userCat l a_l l' (x.user.cat l') k) =
        a_l (x.user.cat l) k +
          ∑ l' ∈ Finset.univ.erase l, θ.userCat l' (x.user.cat l') k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [hcat]
  ring

/-- Additive decomposition of `empiricalRegLoss` along user categorical block $\bm{a}_l$ into the
sum of independent single-category subproblems `userCatSingleObj` over $h \in \mathrm{Fin}(n_l)$. -/
theorem empiricalRegLoss_with_userCat_eq_sum {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (a_l : Fin (nCat l) → Fin K → ℝ) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with userCat := Function.update θ.userCat l a_l} =
      (∑ h : Fin (nCat l), userCatSingleObj w lam₂ X Z θ l h (a_l h)) +
        (lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) +
          lam₂ * ((∑ l' ∈ Finset.univ.erase l, ∑ h, ∑ k, θ.userCat l' h k ^ 2) +
            (∑ l', ∑ h, ∑ k, θ.itemCat l' h k ^ 2)) +
          lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2)) := by
  rw [empiricalRegLoss_def, regPenalty_def]
  simp_rw [latentPairScore_with_userCat]
  have hpart :
      (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          (a_l ((X ij.1 ij.2).user.cat l) ⬝ᵥ
              (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k) +
            (θ.userMat *ᵥ (X ij.1 ij.2).user.num +
              ∑ l' ∈ Finset.univ.erase l, θ.userCat l' ((X ij.1 ij.2).user.cat l')) ⬝ᵥ
              (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k)))) =
      ∑ h : Fin (nCat l), ∑ p ∈ stagePairs T,
        ∑ ij ∈ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).user.cat l = h),
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            (a_l h ⬝ᵥ
                (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k) +
              (θ.userMat *ᵥ (X ij.1 ij.2).user.num +
                ∑ l' ∈ Finset.univ.erase l, θ.userCat l' ((X ij.1 ij.2).user.cat l')) ⬝ᵥ
                (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k *
                  stageFactorVec θ p.1 p.2 k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ij : Fin n × Fin m ↦ (X ij.1 ij.2).user.cat l)
      (t := (Finset.univ : Finset (Fin (nCat l)))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [(Finset.mem_filter.mp hij).2]
  have hreg_cat :
      (∑ l' : Fin d₁, ∑ h : Fin (nCat l'), ∑ k : Fin K,
        Function.update θ.userCat l a_l l' h k ^ 2) =
      (∑ h : Fin (nCat l), ∑ k : Fin K, a_l h k ^ 2) +
        ∑ l' ∈ Finset.univ.erase l, ∑ h : Fin (nCat l'), ∑ k : Fin K, θ.userCat l' h k ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [hpart, hreg_cat]
  dsimp only [userCatSingleObj]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  ring

/-- Parallel decoupling of user categorical block minimization: minimizing jointly over
$\bm{a}_l \ge 0$ is equivalent to minimizing each $\bm{a}_{lh} \ge 0$ independently. -/
theorem userCat_decoupling {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (a_l : Fin (nCat l) → Fin K → ℝ)
    (ha_l : ∀ h k, 0 ≤ a_l h k) :
    IsMinOn
      (fun a_l' ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with userCat := Function.update θ.userCat l a_l'})
      {a_l' | ∀ h k, 0 ≤ a_l' h k} a_l ↔
      ∀ h : Fin (nCat l), IsMinOn (userCatSingleObj w lam₂ X Z θ l h)
        {v : Fin K → ℝ | ∀ k, 0 ≤ v k} (a_l h) := by
  constructor
  · intro hmin h₀
    refine isMinOn_iff.mpr fun v hv ↦ ?_
    let a_l' : Fin (nCat l) → Fin K → ℝ := Function.update a_l h₀ v
    have ha_l' : a_l' ∈ {a_l' | ∀ h k, 0 ≤ a_l' h k} := by
      intro h k
      by_cases hh : h = h₀
      · subst hh; simpa [a_l'] using hv k
      · simp [a_l', hh, ha_l h k]
    have hle := isMinOn_iff.mp hmin a_l' ha_l'
    rw [empiricalRegLoss_with_userCat_eq_sum, empiricalRegLoss_with_userCat_eq_sum] at hle
    have hsum_le :
        (∑ h : Fin (nCat l), userCatSingleObj w lam₂ X Z θ l h (a_l h)) ≤
          ∑ h : Fin (nCat l), userCatSingleObj w lam₂ X Z θ l h (a_l' h) := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)] at hsum_le
    have herase :
        (∑ h ∈ Finset.univ.erase h₀, userCatSingleObj w lam₂ X Z θ l h (a_l' h)) =
          ∑ h ∈ Finset.univ.erase h₀, userCatSingleObj w lam₂ X Z θ l h (a_l h) := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      simp [a_l', Finset.ne_of_mem_erase hh]
    rw [herase] at hsum_le
    have hself : a_l' h₀ = v := Function.update_self h₀ v a_l
    rw [hself] at hsum_le
    linarith
  · intro hmin
    refine isMinOn_iff.mpr fun a_l' ha_l' ↦ ?_
    rw [empiricalRegLoss_with_userCat_eq_sum, empiricalRegLoss_with_userCat_eq_sum]
    have hsum :
        (∑ h : Fin (nCat l), userCatSingleObj w lam₂ X Z θ l h (a_l h)) ≤
          ∑ h : Fin (nCat l), userCatSingleObj w lam₂ X Z θ l h (a_l' h) :=
      Finset.sum_le_sum fun h _ ↦ isMinOn_iff.mp (hmin h) (a_l' h) (ha_l' h)
    linarith


/-- Euclidean $\ell_2$-quadratic strong convexity inequality for `userCatSingleObj` with modulus
$2 \lambda_2$ on $\{\bm{a}_{lh} \ge 0\}$. -/
theorem userCatSingleObj_strongConvex_ineq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₂ : ℝ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (h : Fin (nCat l))
    {u v : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    userCatSingleObj w lam₂ X Z θ l h (a • u + b • v) ≤
      a * userCatSingleObj w lam₂ X Z θ l h u +
        b * userCatSingleObj w lam₂ X Z θ l h v -
        a * b * (lam₂ * ∑ k : Fin K, (u k - v k) ^ 2) :=
  hingeSum_pi_strongConvex_ineq (stagePairs T)
    (fun p ↦ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).user.cat l = h))
    hw (fun p ij k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k)
    (fun p ij ↦ (θ.userMat *ᵥ (X ij.1 ij.2).user.num +
      ∑ l' ∈ Finset.univ.erase l, θ.userCat l' ((X ij.1 ij.2).user.cat l')) ⬝ᵥ
      (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hu hv ha hb hab

/-- Strong convexity of `userCatSingleObj` with modulus $2 \lambda_2$ on $\{\bm{a}_{lh} \ge 0\}$. -/
theorem strongConvexOn_userCatSingleObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (h : Fin (nCat l)) :
    StrongConvexOn {v : Fin K → ℝ | ∀ k, 0 ≤ v k} (2 * lam₂)
      (userCatSingleObj w lam₂ X Z θ l h) :=
  strongConvexOn_hingeSum_pi_add_sq (stagePairs T)
    (fun p ↦ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).user.cat l = h))
    hw (fun p ij k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k)
    (fun p ij ↦ (θ.userMat *ᵥ (X ij.1 ij.2).user.num +
      ∑ l' ∈ Finset.univ.erase l, θ.userCat l' ((X ij.1 ij.2).user.cat l')) ⬝ᵥ
      (fun k ↦ itemLatentVec θ (X ij.1 ij.2).item k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hlam₂.le

end Papers.arxiv_2110_06116
