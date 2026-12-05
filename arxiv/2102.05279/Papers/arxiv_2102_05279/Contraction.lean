module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.CoordChain
public import Papers.arxiv_2102_05279.Spectral

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

/-!
# Contraction of the Magnetization Chain in High Temperatures

Section 2 and the Section 6 variational remark of Heejune Kim, *Cutoff phenomenon of the Glauber
dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`): site-wise monotone coupling, contraction in mean of block Hamming distances,
Perron-weighted and per-block Hamming bounds, monotone magnetization pair contraction, weighted
$\ell^1$ norm contraction, and the variational characterization of $\beta_{\mathrm{cr}}$.

## Main declarations

`monotoneSiteStep`, `monotoneCouplingMatrix`, `sum_monotoneCouplingMatrix_snd_eq_glauberMatrix`,
`sum_monotoneCouplingMatrix_fst_eq_glauberMatrix`, `isStochasticMatrix_monotoneCouplingMatrix`,
`monotoneCouplingRowStochastic`, `monotoneCouplingKernel`,
`markovChainLaw_monotoneCouplingKernel_marginals`, `monotoneCouplingMatrix_eq_zero_of_not_le`,
`pow_monotoneCouplingMatrix_eq_zero_of_not_le`, `ae_le_monotoneCouplingKernel`,
`vecExpect_pow_glauberMatrix_mono`, `vecExpect_monotoneCouplingMatrix`,
`vecExpect_monotoneCouplingMatrix_blockHammingDist`, `abs_blockMag_sub_le_blockHammingDist`,
`abs_meanField_sub_le_sum_blockHammingDist`, `vecExpect_monotoneCouplingMatrix_blockHammingDist_le`,
`vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le`,
`vecExpect_pow_monotoneCouplingMatrix_sum_perronLeftVec_le`,
`vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le_sqrt`,
`vecExpect_pow_magMatrix_magOfState_sub_nonneg`, `vecExpect_pow_magMatrix_magOfState_sub_le`,
`sum_abs_perronLeftVec_mul_vecExpect_pow_magMatrix_sub_le`, `IsBlockComparable`,
`isBlockComparable_canonConfigOfMagState`,
`vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le_hamming`,
`vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le`,
`exists_counterexample_normcontraction_incomparable`, `quad_denom_pos_iff_exists_ne_pos`,
`betaCr_le_quad_ratio_of_pos`, `isLeast_quad_ratio_betaCr`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`): Section `\label{section2}`,
`\thlabel{monotonecontraction}`, `\thlabel{lemma}`, `\thlabel{generalcontraction}`,
`\thlabel{normcontraction}`, and the Section 6 remark at line 1134.

## Source notes

- **Blockwise comparability in the first inequality of `\thlabel{normcontraction}`
  (`arXiv:2102.05279`)**:
  In `main.tex` (`\thlabel{normcontraction}`, lines 449–472), the
  first inequality claims $\mathbb{E}_{\sigma, \sigma'}\|\mathbf{a} \circ \mathbf{S}_t -
  \mathbf{a} \circ \mathbf{S}'_t\|_1 \le g^t \|\mathbf{a} \circ \mathbf{s} - \mathbf{a} \circ
  \mathbf{s}'\|_1$ under the Section 2 coupling for arbitrary $(\sigma, \sigma')$. When
  `¬ IsBlockComparable sizes σ σ'`, $\sigma$ and $\sigma'$ can share magnetization
  $\mathbf{s} = \mathbf{s}'$ while differing pointwise within a block, so updating one common site
  splits their magnetizations at $t = 1$ (`exists_counterexample_normcontraction_incomparable` on
  $K_{2, 2}$ at $\beta = 1 < \beta_{\mathrm{cr}} = 2$). The general Hamming bound is
  `vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le_hamming`, `IsBlockComparable` gives
  `vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le`, and the second inequality
  `sum_abs_perronLeftVec_mul_vecExpect_pow_magMatrix_sub_le` holds unconditionally.
-/
public section
namespace Papers.arxiv_2102_05279
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Pairwise site-wise monotone coupling and order preservation -/
section MonotoneCoupling

/-- Single-site coupled transition weight at site `⟨i, v⟩` from `(σ, σ')` to `r`. -/
noncomputable def monotoneSiteStep {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v : Fin (sizes i)) (r : Config sizes × Config sizes) : ℝ :=
  let q := rPlus β (meanField sizes σ i); let q' := rPlus β (meanField sizes σ' i)
  (if r = (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) then min q q' else 0) +
  (if r = (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ false) then max (q - q') 0
    else 0) +
  (if r = (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ true) then max (q' - q) 0
    else 0) +
  (if r = (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ false) then 1 - max q q'
    else 0)
theorem monotoneSiteStep_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v : Fin (sizes i)) (r : Config sizes × Config sizes) :
    monotoneSiteStep sizes β σ σ' i v r =
      let q := rPlus β (meanField sizes σ i); let q' := rPlus β (meanField sizes σ' i)
      (if r = (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) then min q q'
        else 0) +
      (if r = (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ false) then max (q - q') 0
        else 0) +
      (if r = (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ true) then max (q' - q) 0
        else 0) +
      (if r = (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ false) then 1 - max q q'
        else 0) := by rfl
theorem monotoneSiteStep_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v : Fin (sizes i)) (r : Config sizes × Config sizes) :
    0 ≤ monotoneSiteStep sizes β σ σ' i v r := by
  rw [monotoneSiteStep_def]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs
  · exact le_min (rPlus_pos β _).le (rPlus_pos β _).le
  · exact le_rfl
  · exact le_max_right _ _
  · exact le_rfl
  · exact le_max_right _ _
  · exact le_rfl
  · exact sub_nonneg.mpr (max_le (rPlus_lt_one β _).le (rPlus_lt_one β _).le)
  · exact le_rfl

/-- Transition matrix of the Section 2 site-wise monotone coupling. -/
noncomputable def monotoneCouplingMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p r ↦ (totalVertices sizes : ℝ)⁻¹ *
    ∑ i : Fin m, ∑ v : Fin (sizes i), monotoneSiteStep sizes β p.1 p.2 i v r
theorem monotoneCouplingMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    monotoneCouplingMatrix sizes β = Matrix.of fun p r ↦ (totalVertices sizes : ℝ)⁻¹ *
      ∑ i : Fin m, ∑ v : Fin (sizes i), monotoneSiteStep sizes β p.1 p.2 i v r := by rfl
@[simp, grind =]
theorem monotoneCouplingMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (p r : Config sizes × Config sizes) :
    monotoneCouplingMatrix sizes β p r = (totalVertices sizes : ℝ)⁻¹ *
      ∑ i : Fin m, ∑ v : Fin (sizes i), monotoneSiteStep sizes β p.1 p.2 i v r := by rfl
private lemma monotoneSiteStep_swap {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' τ τ' : Config sizes) (i : Fin m) (v : Fin (sizes i)) :
    monotoneSiteStep sizes β σ' σ i v (τ', τ) = monotoneSiteStep sizes β σ σ' i v (τ, τ') := by
  rw [monotoneSiteStep_def, monotoneSiteStep_def]
  have heq (a b : Config sizes) : ((τ', τ) = (b, a)) ↔ ((τ, τ') = (a, b)) := by
    simp [Prod.ext_iff, and_comm]
  simp only [heq, min_comm, max_comm (rPlus β (meanField sizes σ' i))]; ring
theorem monotoneCouplingMatrix_swap {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' τ τ' : Config sizes) :
    monotoneCouplingMatrix sizes β (σ', σ) (τ', τ) =
      monotoneCouplingMatrix sizes β (σ, σ') (τ, τ') := by
  simp only [monotoneCouplingMatrix_apply, monotoneSiteStep_swap]
private lemma min_add_max_sub_zero (q q' : ℝ) : min q q' + max (q - q') 0 = q := by
  rcases le_total q q' with h | h
  · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
private lemma max_sub_zero_add_one_sub_max (q q' : ℝ) :
    max (q' - q) 0 + (1 - max q q') = 1 - q := by
  rcases le_total q q' with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h]; ring
private lemma max_sub_add_max_sub_eq_abs (q q' : ℝ) :
    max (q - q') 0 + max (q' - q) 0 = |q - q'| := by
  rcases le_total q q' with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]; ring
private lemma sum_ite_prod_snd {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (a a₀ : α) (b₀ : β) (w : ℝ) :
    (∑ b : β, if (a, b) = (a₀, b₀) then w else 0) = if a = a₀ then w else 0 := by
  by_cases ha : a = a₀ <;> simp [ha]

private lemma glauberMatrix_eq_sum_siteUpdate {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ τ : Config sizes) :
    glauberMatrix sizes β σ τ = (totalVertices sizes : ℝ)⁻¹ * ∑ i : Fin m, ∑ v : Fin (sizes i),
      ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
        (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0)) := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [glauberMatrix_def, Matrix.uniformizedChain_apply]
  have h1 : (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ = (totalVertices sizes : ℝ)⁻¹ *
      ∑ _u : MultipartiteVertex sizes, if τ = σ then (1 : ℝ) else 0 := by
    by_cases hst : σ = τ
    · subst hst; simp only [Matrix.one_apply_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        card_multipartiteVertex, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
    · simp only [Matrix.one_apply_ne hst, Ne.symm hst, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  rw [h1, isingGlauberGenerator_apply, ← mul_add, ← Finset.sum_add_distrib, Fintype.sum_sigma]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [isingSingleSiteGenerator_apply, isingGlauberFlipRate_multipartite]
  cases hσ : σ ⟨i, v⟩
  · have hself : Function.update σ ⟨i, v⟩ false = σ := hσ ▸ Function.update_eq_self ⟨i, v⟩ σ
    have hflip : Function.update σ ⟨i, v⟩ true = isingFlipSite σ ⟨i, v⟩ := by
      rw [isingFlipSite_def, hσ]; rfl
    rw [hself, hflip]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hf : τ = isingFlipSite σ ⟨i, v⟩
    · subst hf; simp [isingFlipSite_ne_self σ ⟨i, v⟩]
    · by_cases he : τ = σ
      · subst he; simp only [hf, ↓reduceIte, zero_add]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hf, he]
  · have hself : Function.update σ ⟨i, v⟩ true = σ := hσ ▸ Function.update_eq_self ⟨i, v⟩ σ
    have hflip : Function.update σ ⟨i, v⟩ false = isingFlipSite σ ⟨i, v⟩ := by
      rw [isingFlipSite_def, hσ]; rfl
    rw [hself, hflip]; simp only [↓reduceIte]
    by_cases hf : τ = isingFlipSite σ ⟨i, v⟩
    · subst hf; simp [isingFlipSite_ne_self σ ⟨i, v⟩]
    · by_cases he : τ = σ
      · subst he; simp only [hf, ↓reduceIte, add_zero]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hf, he]

/-- First marginal of `monotoneCouplingMatrix sizes β` equals `glauberMatrix sizes β`. -/
theorem sum_monotoneCouplingMatrix_snd_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, monotoneCouplingMatrix sizes β (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ τ := by
  simp only [monotoneCouplingMatrix_apply, ← Finset.mul_sum]
  rw [glauberMatrix_eq_sum_siteUpdate hn β σ τ]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [monotoneSiteStep_def, Finset.sum_add_distrib, sum_ite_prod_snd]
  set q := rPlus β (meanField sizes σ i); set q' := rPlus β (meanField sizes σ' i)
  have hrm := rPlus_add_rMinus β (meanField sizes σ i)
  have h1 := min_add_max_sub_zero q q'; have h2 := max_sub_zero_add_one_sub_max q q'
  have htf : Function.update σ ⟨i, v⟩ true ≠ Function.update σ ⟨i, v⟩ false :=
    fun h ↦ by simpa using congrFun h ⟨i, v⟩
  by_cases ht : τ = Function.update σ ⟨i, v⟩ true
  · subst ht; simp only [↓reduceIte, htf]; linarith
  · by_cases hf : τ = Function.update σ ⟨i, v⟩ false
    · subst hf; simp only [ht, ↓reduceIte]; linarith
    · simp [ht, hf]

/-- Second marginal of `monotoneCouplingMatrix sizes β` equals `glauberMatrix sizes β`. -/
theorem sum_monotoneCouplingMatrix_fst_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, monotoneCouplingMatrix sizes β (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ' τ' := by
  simp_rw [← monotoneCouplingMatrix_swap sizes β σ σ']
  exact sum_monotoneCouplingMatrix_snd_eq_glauberMatrix hn β σ' σ τ'
theorem monotoneCouplingMatrix_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (p r : Config sizes × Config sizes) : 0 ≤ monotoneCouplingMatrix sizes β p r :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦
      monotoneSiteStep_nonneg sizes β p.1 p.2 i v r)
/-- `monotoneCouplingMatrix sizes β` is row-stochastic whenever `0 < totalVertices sizes`. -/
theorem isStochasticMatrix_monotoneCouplingMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    IsStochasticMatrix (monotoneCouplingMatrix sizes β) := by
  refine ⟨monotoneCouplingMatrix_nonneg sizes β, fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [sum_monotoneCouplingMatrix_snd_eq_glauberMatrix hn β p.1 p.2]
  exact (isStochasticMatrix_glauberMatrix hn β).row_sum p.1
private lemma pow_monotoneCouplingMatrix_swap {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    ∀ t : ℕ, ∀ σ σ' τ τ' : Config sizes, (monotoneCouplingMatrix sizes β ^ t) (σ', σ) (τ', τ) =
      (monotoneCouplingMatrix sizes β ^ t) (σ, σ') (τ, τ')
  | 0, σ, σ', τ, τ' => by
    simp only [pow_zero]; by_cases h : (σ, σ') = (τ, τ')
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun heq ↦
        h (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)]
  | t + 1, σ, σ', τ, τ' => by
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.prodComm (Config sizes) (Config sizes))]
    refine Finset.sum_congr rfl fun ⟨η, η'⟩ _ ↦ ?_; dsimp only [Equiv.prodComm_apply, Prod.swap]
    exact congrArg₂ (· * ·) (pow_monotoneCouplingMatrix_swap sizes β t σ σ' η η')
      (monotoneCouplingMatrix_swap sizes β η η' τ τ')
private lemma sum_pow_monotoneCouplingMatrix_snd {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    ∀ t : ℕ, ∀ σ σ' τ : Config sizes,
      ∑ τ' : Config sizes, (monotoneCouplingMatrix sizes β ^ t) (σ, σ') (τ, τ') =
        (glauberMatrix sizes β ^ t) σ τ
  | 0, σ, σ', τ => by
    simp only [pow_zero]; by_cases h : σ = τ
    · subst h; rw [Matrix.one_apply_eq, Finset.sum_eq_single σ']
      · simp
      · intro τ' _ hne; exact Matrix.one_apply_ne fun heq ↦ hne (Prod.mk.inj heq).2.symm
      · intro hnot; exact (hnot (Finset.mem_univ σ')).elim
    · rw [Matrix.one_apply_ne h]
      exact Finset.sum_eq_zero fun τ' _ ↦ Matrix.one_apply_ne fun heq ↦ h (Prod.mk.inj heq).1
  | t + 1, σ, σ', τ => by
    rw [pow_succ, pow_succ, Matrix.mul_apply]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    have hstep (r : Config sizes × Config sizes) :
        ∑ τ' : Config sizes, (monotoneCouplingMatrix sizes β ^ t) (σ, σ') r *
            monotoneCouplingMatrix sizes β r (τ, τ') =
          (monotoneCouplingMatrix sizes β ^ t) (σ, σ') r * glauberMatrix sizes β r.1 τ := by
      rw [← Finset.mul_sum, sum_monotoneCouplingMatrix_snd_eq_glauberMatrix hn β r.1 r.2 τ]
    simp_rw [hstep]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, sum_pow_monotoneCouplingMatrix_snd hn β t σ σ' η]
/-- Marginal expectation of `f q.1` under `monotoneCouplingMatrix sizes β ^ t`. -/
theorem vecExpect_pow_monotoneCouplingMatrix_fst {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' : Config sizes) (t : ℕ) (f : Config sizes → ℝ) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ')) (fun q ↦ f q.1) =
      vecExpect ((glauberMatrix sizes β ^ t) σ) f := by
  rw [vecExpect_apply, vecExpect_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  dsimp only; rw [← Finset.sum_mul, sum_pow_monotoneCouplingMatrix_snd hn β t σ σ' τ]
/-- Marginal expectation of `f q.2` under `monotoneCouplingMatrix sizes β ^ t`. -/
theorem vecExpect_pow_monotoneCouplingMatrix_snd {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' : Config sizes) (t : ℕ) (f : Config sizes → ℝ) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ')) (fun q ↦ f q.2) =
      vecExpect ((glauberMatrix sizes β ^ t) σ') f := by
  rw [← vecExpect_pow_monotoneCouplingMatrix_fst hn β σ' σ t f, vecExpect_apply, vecExpect_apply,
    ← Equiv.sum_comp (Equiv.prodComm (Config sizes) (Config sizes))]
  refine Finset.sum_congr rfl fun ⟨τ, τ'⟩ _ ↦ ?_; dsimp only [Equiv.prodComm_apply, Prod.swap]
  exact congrArg (· * f τ) (pow_monotoneCouplingMatrix_swap sizes β t σ' σ τ τ')
/-- `ℝ≥0`-valued row-stochastic matrix associated with `monotoneCouplingMatrix sizes β`. -/
noncomputable def monotoneCouplingRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Matrix.rowStochastic ℝ≥0 (Config sizes × Config sizes) :=
  ⟨Matrix.of fun p q ↦ Real.toNNReal (monotoneCouplingMatrix sizes β p q),
    mem_rowStochastic_toNNReal (isStochasticMatrix_monotoneCouplingMatrix hn β)⟩
theorem monotoneCouplingRowStochastic_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    monotoneCouplingRowStochastic hn β =
      ⟨Matrix.of fun p q ↦ Real.toNNReal (monotoneCouplingMatrix sizes β p q),
        mem_rowStochastic_toNNReal (isStochasticMatrix_monotoneCouplingMatrix hn β)⟩ := by rfl
@[simp, grind =]
theorem monotoneCouplingRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    ((monotoneCouplingRowStochastic hn β).val p q : ℝ) = monotoneCouplingMatrix sizes β p q :=
  Real.coe_toNNReal _ (monotoneCouplingMatrix_nonneg sizes β p q)
/-- Markov transition kernel on `Config sizes × Config sizes` for the Section 2 coupling. -/
noncomputable def monotoneCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Kernel (Config sizes × Config sizes) (Config sizes × Config sizes) :=
  Matrix.rowStochastic.toKernel (monotoneCouplingRowStochastic hn β)
theorem monotoneCouplingKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : monotoneCouplingKernel hn β =
      Matrix.rowStochastic.toKernel (monotoneCouplingRowStochastic hn β) := by rfl
instance instIsMarkovKernelMonotoneCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (monotoneCouplingKernel hn β) := by
  rw [monotoneCouplingKernel_def]; infer_instance
@[simp, grind =]
theorem monotoneCouplingKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    monotoneCouplingKernel hn β p {q} = ENNReal.ofReal (monotoneCouplingMatrix sizes β p q) := by
  rw [monotoneCouplingKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (monotoneCouplingMatrix_nonneg sizes β p q)]
  congr 1; apply NNReal.coe_injective; simp
/-- **Exact Glauber path-space marginals for `monotoneCouplingKernel`**. -/
theorem markovChainLaw_monotoneCouplingKernel_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ν : Measure (Config sizes × Config sizes))
    [IsFiniteMeasure ν] :
    (markovChainLaw ν (monotoneCouplingKernel hn β)).map (fun ω n ↦ (ω n).1) =
        markovChainLaw (ν.map Prod.fst) (glauberKernel hn β) ∧
      (markovChainLaw ν (monotoneCouplingKernel hn β)).map (fun ω n ↦ (ω n).2) =
        markovChainLaw (ν.map Prod.snd) (glauberKernel hn β) := by
  refine ⟨Measure.markovChainLaw_map_comp ν (monotoneCouplingKernel hn β) (glauberKernel hn β)
      (measurable_of_finite _) fun p ↦ Measure.ext_of_singleton fun τ ↦ ?_,
    Measure.markovChainLaw_map_comp ν (monotoneCouplingKernel hn β) (glauberKernel hn β)
      (measurable_of_finite _) fun p ↦ Measure.ext_of_singleton fun τ' ↦ ?_⟩
  · rw [glauberKernel_apply_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ)]
    have hpre : Prod.fst ⁻¹' {τ} =
        ⋃ τ' : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext ⟨η, η'⟩; simp [eq_comm]
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [monotoneCouplingKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
      (fun τ' _ ↦ monotoneCouplingMatrix_nonneg sizes β p (τ, τ')),
      sum_monotoneCouplingMatrix_snd_eq_glauberMatrix hn β p.1 p.2 τ]
  · rw [glauberKernel_apply_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ')]
    have hpre : Prod.snd ⁻¹' {τ'} =
        ⋃ τ : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext ⟨η, η'⟩; simp [eq_comm]
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [monotoneCouplingKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
      (fun τ _ ↦ monotoneCouplingMatrix_nonneg sizes β p (τ, τ')),
      sum_monotoneCouplingMatrix_fst_eq_glauberMatrix hn β p.1 p.2 τ']
private lemma meanField_mono {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes} (hle : σ ≤ σ')
    (i : Fin m) : meanField sizes σ i ≤ meanField sizes σ' i := by
  rw [meanField_def, meanField_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsub := blockMag_sub_eq_of_le sizes hle j
  have hnn : 0 ≤ 2 * (blockHammingDist sizes j σ σ' : ℝ) / (totalVertices sizes : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith
private lemma update_le_update_of_le {V : Type*} [DecidableEq V] {σ σ' : V → Bool}
    (hle : σ ≤ σ') (u : V) {b₁ b₂ : Bool} (hb : b₁ ≤ b₂) :
    Function.update σ u b₁ ≤ Function.update σ' u b₂ := fun w ↦ by
  by_cases hw : w = u
  · subst hw; simpa using hb
  · simpa [hw] using hle w
/-- **One-step order preservation of `monotoneCouplingMatrix`** for `0 ≤ β`. -/
theorem monotoneCouplingMatrix_eq_zero_of_not_le {m : ℕ} (sizes : Fin m → ℕ) {β : ℝ}
    (hβ : 0 ≤ β) {σ σ' τ τ' : Config sizes} (hle : σ ≤ σ') (hnot : ¬ (τ ≤ τ')) :
    monotoneCouplingMatrix sizes β (σ, σ') (τ, τ') = 0 := by
  rw [monotoneCouplingMatrix_apply, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_)
  rw [monotoneSiteStep_def]
  have hmax0 : max (rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (rPlus_mono hβ (meanField_mono sizes hle i)))
  have hne_tt : (τ, τ') ≠ (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) :=
    fun h ↦ hnot <| by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact update_le_update_of_le hle _ le_rfl
  have hne_ft : (τ, τ') ≠ (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ true) :=
    fun h ↦ hnot <| by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact update_le_update_of_le hle _ (Bool.false_le _)
  have hne_ff : (τ, τ') ≠ (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ false) :=
    fun h ↦ hnot <| by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact update_le_update_of_le hle _ le_rfl
  simp [hmax0, hne_tt, hne_ft, hne_ff]
/-- **`t`-step order preservation of `monotoneCouplingMatrix`** for `0 ≤ β`. -/
theorem pow_monotoneCouplingMatrix_eq_zero_of_not_le {m : ℕ} (sizes : Fin m → ℕ) {β : ℝ}
    (hβ : 0 ≤ β) : ∀ t : ℕ, ∀ {σ σ' τ τ' : Config sizes}, σ ≤ σ' → ¬ (τ ≤ τ') →
      (monotoneCouplingMatrix sizes β ^ t) (σ, σ') (τ, τ') = 0
  | 0, _, _, _, _, hle, hnot => by
    rw [pow_zero]
    exact Matrix.one_apply_ne fun h ↦ hnot ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ hle)
  | t + 1, _, _, _, _, hle, hnot => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.1 ≤ r.2
    · rw [monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ hr hnot, mul_zero]
    · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t hle hr, zero_mul]
private lemma markovChainLaw_ae_mem_of_absorbing {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) (habs : ∀ x ∈ A, ∀ y, y ∉ A → κ x {y} = 0)
    (ν : Measure S) (hν : ν Aᶜ = 0) (t : ℕ) : ∀ᵐ ω ∂(markovChainLaw ν κ), ω t ∈ A := by
  classical
  let _instFin : Fintype S := Fintype.ofFinite S
  induction t with
  | zero =>
    have hsub : {ω : ℕ → S | ω 0 ∉ A} = (fun ω ↦ ω 0) ⁻¹' Aᶜ := rfl
    exact ae_iff.mpr (by rw [hsub, ← Measure.map_apply (measurable_pi_apply 0) (.of_discrete),
      markovChainLaw_map_eval_zero, hν])
  | succ t ih =>
    have hstep : markovChainLaw ν κ {ω | ω t ∈ A ∧ ω (t + 1) ∉ A} = 0 := by
      have hev : {ω : ℕ → S | ω t ∈ A ∧ ω (t + 1) ∉ A} =
          ((fun (ω : ℕ → S) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹'
            {w : Fin (t + 1) → S | w (Fin.last t) ∈ A}) ∩
          (fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' Aᶜ := by ext ω; simp [Fin.val_last]
      have hB : MeasurableSet[Filtration.piLE t] ((fun (ω : ℕ → S) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹'
          {w : Fin (t + 1) → S | w (Fin.last t) ∈ A}) := by
        rw [Filtration.piLE_eq_comap_prefix]; exact ⟨_, .of_discrete, rfl⟩
      rw [hev, Measure.markovChainLaw_inter_preimage_eval_succ ν κ t hB .of_discrete]
      refine setLIntegral_eq_zero (Filtration.le _ t _ hB) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last] at hω
      have hpre : Aᶜ = ⋃ y ∈ Finset.univ.filter (· ∉ A), ({y} : Set S) := by ext y; simp
      rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ measurableSet_singleton _]
      exact Finset.sum_eq_zero fun y hy ↦ habs (ω t) hω y (Finset.mem_filter.mp hy).2
    have hle : markovChainLaw ν κ {ω | ω (t + 1) ∉ A} ≤
        markovChainLaw ν κ {ω | ω t ∉ A} + markovChainLaw ν κ {ω | ω t ∈ A ∧ ω (t + 1) ∉ A} :=
      (measure_mono fun ω hω ↦ if ht : ω t ∈ A then Or.inr ⟨ht, hω⟩ else Or.inl ht).trans
        (measure_union_le _ _)
    rw [ae_iff.mp ih, hstep, add_zero] at hle; exact ae_iff.mpr (nonpos_iff_eq_zero.mp hle)
/-- **Almost-sure path-space monotonicity under `monotoneCouplingKernel`**. -/
theorem ae_le_monotoneCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {σ₀ σ₀' : Config sizes}
    (hle : σ₀ ≤ σ₀') (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac (σ₀, σ₀')) (monotoneCouplingKernel hn β)),
      (ω t).1 ≤ (ω t).2 :=
  markovChainLaw_ae_mem_of_absorbing (monotoneCouplingKernel hn β) {p | p.1 ≤ p.2}
    (fun p hp q hq ↦ by
      rw [monotoneCouplingKernel_apply_singleton,
        monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ hp hq, ENNReal.ofReal_zero])
    _ (by rw [Measure.dirac_apply]; simp [hle]) t
/-- **Stochastic monotonicity of the ferromagnetic Glauber chain**. -/
theorem vecExpect_pow_glauberMatrix_mono {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {σ σ' : Config sizes} (hle : σ ≤ σ')
    {f : Config sizes → ℝ} (hf : Monotone f) (t : ℕ) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) f ≤ vecExpect ((glauberMatrix sizes β ^ t) σ') f := by
  rw [← vecExpect_pow_monotoneCouplingMatrix_fst hn β σ σ' t f,
    ← vecExpect_pow_monotoneCouplingMatrix_snd hn β σ σ' t f, vecExpect_apply, vecExpect_apply]
  have hK := (isStochasticMatrix_monotoneCouplingMatrix hn β).pow t
  refine Finset.sum_le_sum fun q _ ↦ ?_; by_cases hq : q.1 ≤ q.2
  · exact mul_le_mul_of_nonneg_left (hf hq) (hK.nonneg (σ, σ') q)
  · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t hle hq, zero_mul, zero_mul]
end MonotoneCoupling

/-! ### 2. Contraction in mean for the monotone coupling (`\thlabel{monotonecontraction}`) -/
section MonotoneContraction
/-- One-step expectation of an arbitrary coupled observable `g` under `monotoneCouplingMatrix`. -/
theorem vecExpect_monotoneCouplingMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (g : Config sizes × Config sizes → ℝ) :
    vecExpect (monotoneCouplingMatrix sizes β (σ, σ')) g =
      (totalVertices sizes : ℝ)⁻¹ * ∑ i : Fin m, ∑ v : Fin (sizes i),
        let q := rPlus β (meanField sizes σ i); let q' := rPlus β (meanField sizes σ' i)
        (min q q' * g (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) +
          max (q - q') 0 * g (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ false) +
          max (q' - q) 0 * g (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ true) +
          (1 - max q q') *
            g (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ false)) := by
  rw [vecExpect_apply]
  have hpull : ∑ r : Config sizes × Config sizes, monotoneCouplingMatrix sizes β (σ, σ') r * g r =
      (totalVertices sizes : ℝ)⁻¹ * ∑ r : Config sizes × Config sizes,
        (∑ i : Fin m, ∑ v : Fin (sizes i), monotoneSiteStep sizes β σ σ' i v r) * g r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [monotoneCouplingMatrix_apply]; ring
  rw [hpull]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [monotoneSiteStep_def, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma blockHammingDist_update_ne {m : ℕ} (sizes : Fin m → ℕ) {i j : Fin m} (hji : j ≠ i)
    (σ σ' : Config sizes) (v : Fin (sizes j)) (b₁ b₂ : Bool) :
    blockHammingDist sizes i (Function.update σ ⟨j, v⟩ b₁) (Function.update σ' ⟨j, v⟩ b₂) =
      blockHammingDist sizes i σ σ' := by
  rw [blockHammingDist_def, blockHammingDist_def]; congr 1; ext w
  simp [Function.update_of_ne (fun h : (⟨i, w⟩ : MultipartiteVertex sizes) = ⟨j, v⟩ ↦
    hji (congrArg Sigma.fst h).symm)]
private lemma blockHammingDist_update_eq {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (σ σ' : Config sizes) (v : Fin (sizes i)) (b₁ b₂ : Bool) :
    (blockHammingDist sizes i (Function.update σ ⟨i, v⟩ b₁)
        (Function.update σ' ⟨i, v⟩ b₂) : ℝ) =
      ((blockHammingDist sizes i σ σ' : ℝ) - if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then 1 else 0) +
        if b₁ ≠ b₂ then 1 else 0 := by
  set S := Finset.univ.filter fun w : Fin (sizes i) ↦ σ ⟨i, w⟩ ≠ σ' ⟨i, w⟩
  set T := Finset.univ.filter fun w : Fin (sizes i) ↦
    Function.update σ ⟨i, v⟩ b₁ ⟨i, w⟩ ≠ Function.update σ' ⟨i, v⟩ b₂ ⟨i, w⟩
  have hST : T.erase v = S.erase v := by
    ext w; simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hw, hne⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hne⟩ ↦ ⟨hw, ?_⟩⟩ <;>
    · have hne_u : (⟨i, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦ hw (by simpa using h)
      simpa [Function.update_of_ne hne_u] using hne
  have hScard : ((S.erase v).card : ℝ) =
      (blockHammingDist sizes i σ σ' : ℝ) - if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then 1 else 0 := by
    rw [blockHammingDist_def]
    change ((S.erase v).card : ℝ) = (S.card : ℝ) - if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then 1 else 0
    by_cases hv : σ ⟨i, v⟩ = σ' ⟨i, v⟩
    · simp [hv, Finset.erase_eq_of_notMem (show v ∉ S by simp [S, hv])]
    · have hc := Finset.card_erase_add_one (show v ∈ S from Finset.mem_filter.mpr ⟨mem_univ v, hv⟩)
      simp [hv, (by omega : (S.erase v).card = S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card)]
  have hTcard : (T.card : ℝ) = ((T.erase v).card : ℝ) + if b₁ ≠ b₂ then 1 else 0 := by
    by_cases hb : b₁ = b₂
    · simp [hb, Finset.erase_eq_of_notMem (show v ∉ T by simp [T, hb])]
    · have hc := Finset.card_erase_add_one (show v ∈ T from Finset.mem_filter.mpr
        ⟨mem_univ v, by rw [Function.update_self, Function.update_self]; exact hb⟩)
      simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte]; exact_mod_cast hc.symm
  rw [blockHammingDist_def]; change (T.card : ℝ) = _; rw [hTcard, hST, hScard]
/-- **Exact one-step expected `blockHammingDist` formula** under `monotoneCouplingMatrix`. -/
theorem vecExpect_monotoneCouplingMatrix_blockHammingDist {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' : Config sizes) (i : Fin m) :
    vecExpect (monotoneCouplingMatrix sizes β (σ, σ'))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) =
      (1 - 1 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) +
        partProp sizes i * |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)| := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [vecExpect_monotoneCouplingMatrix]
  have hinner (j : Fin m) (v : Fin (sizes j)) :
      (let q := rPlus β (meanField sizes σ j); let q' := rPlus β (meanField sizes σ' j)
       min q q' * (blockHammingDist sizes i
           (Function.update σ ⟨j, v⟩ true) (Function.update σ' ⟨j, v⟩ true) : ℝ) +
         max (q - q') 0 * (blockHammingDist sizes i
           (Function.update σ ⟨j, v⟩ true) (Function.update σ' ⟨j, v⟩ false) : ℝ) +
         max (q' - q) 0 * (blockHammingDist sizes i
           (Function.update σ ⟨j, v⟩ false) (Function.update σ' ⟨j, v⟩ true) : ℝ) +
         (1 - max q q') * (blockHammingDist sizes i
           (Function.update σ ⟨j, v⟩ false) (Function.update σ' ⟨j, v⟩ false) : ℝ)) =
      (blockHammingDist sizes i σ σ' : ℝ) +
        if j = i then |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)| -
          if σ ⟨j, v⟩ ≠ σ' ⟨j, v⟩ then 1 else 0 else 0 := by
    set q := rPlus β (meanField sizes σ j); set q' := rPlus β (meanField sizes σ' j)
    have hw_sum : min q q' + max (q - q') 0 + max (q' - q) 0 + (1 - max q q') = 1 := by
      linarith [min_add_max_sub_zero q q', max_sub_zero_add_one_sub_max q q']
    by_cases hji : j = i
    · subst hji; have hw_diff := max_sub_add_max_sub_eq_abs q q'
      simp only [blockHammingDist_update_eq, ↓reduceIte, ne_eq, not_true_eq_false,
        Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, add_zero]
      set b : ℝ := (blockHammingDist sizes j σ σ' : ℝ) - if ¬σ ⟨j, v⟩ = σ' ⟨j, v⟩ then 1 else 0
      calc min q q' * b + max (q - q') 0 * (b + 1) + max (q' - q) 0 * (b + 1) + (1 - max q q') * b
          = (min q q' + max (q - q') 0 + max (q' - q) 0 + (1 - max q q')) * b +
              (max (q - q') 0 + max (q' - q) 0) := by ring
        _ = (blockHammingDist sizes j σ σ' : ℝ) +
              (|q - q'| - if ¬σ ⟨j, v⟩ = σ' ⟨j, v⟩ then 1 else 0) := by
              rw [hw_sum, hw_diff]; dsimp only [b]; ring
    · simp only [blockHammingDist_update_ne sizes hji, hji, ↓reduceIte, add_zero]
      calc min q q' * (blockHammingDist sizes i σ σ' : ℝ) +
            max (q - q') 0 * (blockHammingDist sizes i σ σ' : ℝ) +
            max (q' - q) 0 * (blockHammingDist sizes i σ σ' : ℝ) +
            (1 - max q q') * (blockHammingDist sizes i σ σ' : ℝ)
          = (min q q' + max (q - q') 0 + max (q' - q) 0 + (1 - max q q')) *
              (blockHammingDist sizes i σ σ' : ℝ) := by ring
        _ = (blockHammingDist sizes i σ σ' : ℝ) := by rw [hw_sum, one_mul]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hconst : (∑ j : Fin m, ∑ _v : Fin (sizes j), (blockHammingDist sizes i σ σ' : ℝ)) =
      (totalVertices sizes : ℝ) * (blockHammingDist sizes i σ σ' : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, totalVertices_def]
  have hdiag : (∑ j : Fin m, ∑ v : Fin (sizes j), if j = i then
        |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)| -
          if σ ⟨j, v⟩ ≠ σ' ⟨j, v⟩ then (1 : ℝ) else 0 else 0) =
      (sizes i : ℝ) * |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)| -
        (blockHammingDist sizes i σ σ' : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; rw [blockHammingDist_def, Finset.sum_boole]
    · intro j _ hji; simp [hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hconst, hdiag, partProp_def]; field_simp [hn0]; ring

/-- Block magnetization difference is bounded by `(2 / n) * blockHammingDist`. -/
theorem abs_blockMag_sub_le_blockHammingDist {m : ℕ} (sizes : Fin m → ℕ)
    (σ σ' : Config sizes) (i : Fin m) :
    |blockMag sizes σ i - blockMag sizes σ' i| ≤
      (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) := by
  rw [blockMag_def, blockMag_def, ← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (Nat.cast_nonneg _)
  have hterm (v : Fin (sizes i)) : |isingSpin (σ ⟨i, v⟩) - isingSpin (σ' ⟨i, v⟩)| =
      if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then (2 : ℝ) else 0 := by
    cases σ ⟨i, v⟩ <;> cases σ' ⟨i, v⟩ <;> norm_num
  simp only [hterm, blockHammingDist_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero]; ring

/-- Mean-field difference is bounded by `(2 / n) * ∑ j ≠ i, blockHammingDist sizes j σ σ'`. -/
theorem abs_meanField_sub_le_sum_blockHammingDist {m : ℕ} (sizes : Fin m → ℕ)
    (σ σ' : Config sizes) (i : Fin m) :
    |meanField sizes σ i - meanField sizes σ' i| ≤ (2 / (totalVertices sizes : ℝ)) *
      ∑ j ∈ Finset.univ.erase i, (blockHammingDist sizes j σ σ' : ℝ) := by
  rw [meanField_def, meanField_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_blockMag_sub_le_blockHammingDist sizes σ σ' j)

/-- **One-step contraction in mean for `monotoneCouplingMatrix`**
(`\thlabel{monotonecontraction}`, $t = 1$). -/
theorem vecExpect_monotoneCouplingMatrix_blockHammingDist_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) (i : Fin m) :
    vecExpect (monotoneCouplingMatrix sizes β (σ, σ'))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ
        (fun j ↦ (blockHammingDist sizes j σ σ' : ℝ))) i := by
  rw [vecExpect_monotoneCouplingMatrix_blockHammingDist hn β σ σ' i]
  have hmul : partProp sizes i * |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)| ≤
      ∑ j ∈ Finset.univ.erase i, (partProp sizes i * β / (totalVertices sizes : ℝ)) *
        (blockHammingDist sizes j σ σ' : ℝ) :=
    calc partProp sizes i * |rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)|
        ≤ partProp sizes i * (|β| / 2 * |meanField sizes σ i - meanField sizes σ' i|) :=
          mul_le_mul_of_nonneg_left (abs_rPlus_sub_rPlus_le β _ _) (partProp_nonneg sizes i)
      _ ≤ partProp sizes i * ((β / 2) * ((2 / (totalVertices sizes : ℝ)) *
            ∑ j ∈ Finset.univ.erase i, (blockHammingDist sizes j σ σ' : ℝ))) := by
          rw [abs_of_nonneg hβ]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_meanField_sub_le_sum_blockHammingDist sizes σ σ' i) (by positivity))
            (partProp_nonneg sizes i)
      _ = ∑ j ∈ Finset.univ.erase i, (partProp sizes i * β / (totalVertices sizes : ℝ)) *
            (blockHammingDist sizes j σ σ' : ℝ) := by
          rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ
        (fun j ↦ (blockHammingDist sizes j σ σ' : ℝ))) i =
      (1 - 1 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) +
        ∑ j ∈ Finset.univ.erase i, (partProp sizes i * β / (totalVertices sizes : ℝ)) *
          (blockHammingDist sizes j σ σ' : ℝ) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), contractionMatrix_apply]
    simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [contractionMatrix_apply, (Finset.ne_of_mem_erase hj).symm]
  rw [hrhs]; linarith

/-- **`t`-step contraction in mean for `monotoneCouplingMatrix`**
(`\thlabel{monotonecontraction}`). -/
theorem vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) (t : ℕ)
    (i : Fin m) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
        (fun j ↦ (blockHammingDist sizes j σ σ' : ℝ))) i := by
  induction t generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_mulVec, vecExpect_apply, Finset.sum_eq_single (σ, σ')]
    · simp
    · intro q _ hne; simp [Matrix.one_apply_ne hne.symm]
    · intro hnot; exact (hnot (Finset.mem_univ (σ, σ'))).elim
  | succ t ih =>
    set K := monotoneCouplingMatrix sizes β
    set A := contractionMatrix (partProp sizes) (totalVertices sizes) β
    have hK_nn := ((isStochasticMatrix_monotoneCouplingMatrix hn β).pow t).nonneg
    have hA_nn := contractionMatrix_nonneg hn hβ (partProp_nonneg sizes)
    have hmarkov : vecExpect ((K ^ (t + 1)) (σ, σ'))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) =
      ∑ r : Config sizes × Config sizes, (K ^ t) (σ, σ') r *
        vecExpect (K r) (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) := by
      rw [pow_succ, vecExpect_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [vecExpect_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmarkov]
    calc ∑ r : Config sizes × Config sizes, (K ^ t) (σ, σ') r *
            vecExpect (K r) (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ))
        ≤ ∑ r : Config sizes × Config sizes, (K ^ t) (σ, σ') r *
            (A *ᵥ (fun j ↦ (blockHammingDist sizes j r.1 r.2 : ℝ))) i :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (vecExpect_monotoneCouplingMatrix_blockHammingDist_le hn hβ r.1 r.2 i) (hK_nn _ r)
      _ = ∑ j : Fin m, A i j *
            vecExpect ((K ^ t) (σ, σ')) (fun r ↦ (blockHammingDist sizes j r.1 r.2 : ℝ)) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, vecExpect_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ ∑ j : Fin m, A i j * (A ^ t *ᵥ (fun k ↦ (blockHammingDist sizes k σ σ' : ℝ))) j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hA_nn i j)
      _ = (A ^ (t + 1) *ᵥ (fun k ↦ (blockHammingDist sizes k σ σ' : ℝ))) i := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
end MonotoneContraction

/-! ### 3. Perron-weighted and per-block Hamming contraction (`\thlabel{lemma}`) -/
section WeightedContraction
private lemma perronLeftVec_vecMul_pow_contractionMatrix {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) (t : ℕ) :
    perronLeftVec p ᵥ* (contractionMatrix p n β ^ t) =
      perronEigenvalue p n β ^ t • perronLeftVec p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul,
      perronLeftVec_vecMul_contractionMatrix hm hp n β, smul_smul, pow_succ]
private lemma vecExpect_sum_right {Ω ι : Type*} [Fintype Ω] (μ : Ω → ℝ) (s : Finset ι)
    (f : ι → Ω → ℝ) : vecExpect μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, vecExpect μ (f i) := by
  simp only [vecExpect_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- **Perron-weighted Hamming contraction** (`\thlabel{lemma}`, part 1). -/
theorem vecExpect_pow_monotoneCouplingMatrix_sum_perronLeftVec_le {m : ℕ}
    {sizes : Fin m → ℕ} (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (σ σ' : Config sizes) (t : ℕ) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ ∑ i : Fin m,
          perronLeftVec (partProp sizes) i * (blockHammingDist sizes i q.1 q.2 : ℝ)) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        ∑ i : Fin m, perronLeftVec (partProp sizes) i * (blockHammingDist sizes i σ σ' : ℝ) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  set a := perronLeftVec (partProp sizes)
  set A := contractionMatrix (partProp sizes) (totalVertices sizes) β
  set d₀ : Fin m → ℝ := fun j ↦ (blockHammingDist sizes j σ σ' : ℝ)
  rw [vecExpect_sum_right]
  simp_rw [show ∀ i : Fin m, vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
      (fun q ↦ a i * (blockHammingDist sizes i q.1 q.2 : ℝ)) =
    a i * vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
      (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) from fun i ↦ vecExpect_smul_right _ (a i) _]
  calc ∑ i : Fin m, a i * vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
          (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ))
      ≤ a ⬝ᵥ (A ^ t *ᵥ d₀) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le hn hβ σ σ' t i)
          (perronLeftVec_pos hp i).le
    _ = (a ᵥ* A ^ t) ⬝ᵥ d₀ := Matrix.dotProduct_mulVec a (A ^ t) d₀
    _ = perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t * ∑ i : Fin m, a i * d₀ i :=
        by rw [perronLeftVec_vecMul_pow_contractionMatrix hm hp (totalVertices sizes) β t]
           dsimp only [a]; simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- **Per-block Hamming contraction** (`\thlabel{lemma}`, part 2). -/
theorem vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le_sqrt {m : ℕ}
    {sizes : Fin m → ℕ} (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (σ σ' : Config sizes) (t : ℕ) (i : Fin m) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) ≤
      (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
        perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos i)
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  set A := contractionMatrix (partProp sizes) (totalVertices sizes) β
  have hAt_nn := Matrix.pow_apply_nonneg
    (contractionMatrix_nonneg hn hβ (partProp_nonneg sizes)) t
  have hd_le (j : Fin m) :
      (blockHammingDist sizes j σ σ' : ℝ) ≤ (totalVertices sizes : ℝ) * partProp sizes j := by
    rw [totalVertices_mul_partProp hn j]; exact_mod_cast blockHammingDist_le sizes j σ σ'
  calc vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
          (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ))
      ≤ (A ^ t *ᵥ (fun j ↦ (blockHammingDist sizes j σ σ' : ℝ))) i :=
        vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le hn hβ σ σ' t i
    _ ≤ (totalVertices sizes : ℝ) * (A ^ t *ᵥ partProp sizes) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc (A ^ t) i j * (blockHammingDist sizes j σ σ' : ℝ)
            ≤ (A ^ t) i j * ((totalVertices sizes : ℝ) * partProp sizes j) :=
              mul_le_mul_of_nonneg_left (hd_le j) (hAt_nn i j)
          _ = (totalVertices sizes : ℝ) * ((A ^ t) i j * partProp sizes j) := by ring
    _ ≤ (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_contractionMatrix_mulVec_prop_apply_le hn hβ hp (sum_partProp_eq_one hn) t i)
          (Nat.cast_nonneg _)
end WeightedContraction

/-! ### 4. Monotone magnetization pairs (`\thlabel{generalcontraction}`) -/
section MonotoneMagPairs
private lemma mul_mulVec_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ)
    (x : n → ℝ) (i : n) : c * (M *ᵥ x) i = (M *ᵥ (fun j ↦ c * x j)) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
private lemma vecExpect_pow_magMatrix_sub_eq_monotoneCoupling {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {s s' : MagState sizes}
    (hle : s' ≤ s) (t : ℕ) (i : Fin m) :
    vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) -
        vecExpect ((magMatrix sizes β ^ t) s') (fun u ↦ magOfState sizes u i) =
      (2 / (totalVertices sizes : ℝ)) * vecExpect ((monotoneCouplingMatrix sizes β ^ t)
          (canonConfigOfMagState sizes s', canonConfigOfMagState sizes s))
        (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) := by
  set σ := canonConfigOfMagState sizes s; set σ' := canonConfigOfMagState sizes s'
  have hσσ' : σ' ≤ σ := monotone_canonConfigOfMagState sizes hle
  have hs_eq (w : MagState sizes) :
      vecExpect ((magMatrix sizes β ^ t) w) (fun u ↦ magOfState sizes u i) =
        vecExpect ((glauberMatrix sizes β ^ t) (canonConfigOfMagState sizes w))
          (fun τ ↦ blockMag sizes τ i) := by
    simpa [configToMagState_canonConfigOfMagState, magOfState_configToMagState] using
      (vecExpect_pow_glauberMatrix_comp_configToMagState sizes β t
        (canonConfigOfMagState sizes w) (fun u ↦ magOfState sizes u i)).symm
  rw [hs_eq s, hs_eq s',
    ← vecExpect_pow_monotoneCouplingMatrix_snd hn β σ' σ t (fun τ ↦ blockMag sizes τ i),
    ← vecExpect_pow_monotoneCouplingMatrix_fst hn β σ' σ t (fun τ ↦ blockMag sizes τ i),
    ← vecExpect_sub_right, ← vecExpect_smul_right, vecExpect_apply, vecExpect_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q.1 ≤ q.2
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockMag_sub_eq_of_le sizes hq i]; ring
  · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t hσσ' hq, zero_mul, zero_mul]

/-- **Nonnegativity of expected magnetization differences for monotone pairs**
(`\thlabel{generalcontraction}`, lower bound). -/
theorem vecExpect_pow_magMatrix_magOfState_sub_nonneg {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {s s' : MagState sizes}
    (hle : s' ≤ s) (t : ℕ) (i : Fin m) :
    0 ≤ vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) -
      vecExpect ((magMatrix sizes β ^ t) s') (fun u ↦ magOfState sizes u i) := by
  rw [vecExpect_pow_magMatrix_sub_eq_monotoneCoupling hn hβ hle t i, vecExpect_apply]
  have hK := ((isStochasticMatrix_monotoneCouplingMatrix hn β).pow t).nonneg
  exact mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hK _ q) (Nat.cast_nonneg _))

/-- **Contraction bound for monotone magnetization pairs**
(`\thlabel{generalcontraction}`, upper bound). -/
theorem vecExpect_pow_magMatrix_magOfState_sub_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {s s' : MagState sizes}
    (hle : s' ≤ s) (t : ℕ) (i : Fin m) :
    vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) -
        vecExpect ((magMatrix sizes β ^ t) s') (fun u ↦ magOfState sizes u i) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
        (fun j ↦ magOfState sizes s j - magOfState sizes s' j)) i := by
  set σ := canonConfigOfMagState sizes s; set σ' := canonConfigOfMagState sizes s'
  have hmag_diff (j : Fin m) :
      (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes j σ' σ : ℝ) =
        magOfState sizes s j - magOfState sizes s' j := by
    have hb := blockMag_sub_eq_of_le sizes (monotone_canonConfigOfMagState sizes hle) j
    simp only [← magOfState_configToMagState, configToMagState_canonConfigOfMagState] at hb
    linarith [show 2 * (blockHammingDist sizes j σ' σ : ℝ) / (totalVertices sizes : ℝ) =
      (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes j σ' σ : ℝ) by ring]
  rw [vecExpect_pow_magMatrix_sub_eq_monotoneCoupling hn hβ hle t i]
  refine (mul_le_mul_of_nonneg_left
    (vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le hn hβ σ' σ t i)
    (div_nonneg zero_le_two (Nat.cast_nonneg _))).trans_eq ?_
  rw [mul_mulVec_apply]; simp_rw [hmag_diff]
end MonotoneMagPairs

/-! ### 5. Weighted $\ell^1$ norm contraction (`\thlabel{normcontraction}`) and counterexample -/
section NormContraction
private lemma mulVec_apply_of_eq_zero {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (x : n → ℝ) (i j : n) (h0 : ∀ l, l ≠ j → x l = 0) : (M *ᵥ x) i = M i j * x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · intro l _ hl; rw [h0 l hl, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim
private lemma magOfState_congr {m : ℕ} (sizes : Fin m → ℕ) {w₁ w₂ : MagState sizes} {l : Fin m}
    (h : w₁ l = w₂ l) : magOfState sizes w₁ l = magOfState sizes w₂ l := by
  rw [magOfState_def, magOfState_def, h]
private lemma abs_vecExpect_pow_magMatrix_sub_le_coord {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) {u₀ u₁ : MagState sizes} {j : Fin m}
    (hother : ∀ l ≠ j, u₀ l = u₁ l) (t : ℕ) (i : Fin m) :
    |vecExpect ((magMatrix sizes β ^ t) u₀) (fun u ↦ magOfState sizes u i) -
        vecExpect ((magMatrix sizes β ^ t) u₁) (fun u ↦ magOfState sizes u i)| ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t) i j *
        |magOfState sizes u₀ j - magOfState sizes u₁ j| := by
  have hcase {w₀ w₁ : MagState sizes} (ho : ∀ l ≠ j, w₀ l = w₁ l) (hle : w₁ j ≤ w₀ j) :
      |vecExpect ((magMatrix sizes β ^ t) w₀) (fun u ↦ magOfState sizes u i) -
          vecExpect ((magMatrix sizes β ^ t) w₁) (fun u ↦ magOfState sizes u i)| ≤
        (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t) i j *
          |magOfState sizes w₀ j - magOfState sizes w₁ j| := by
    have hpair : w₁ ≤ w₀ := fun l ↦ if hl : l = j then hl ▸ hle else (ho l hl).symm.le
    have hdiff_nn : 0 ≤ magOfState sizes w₀ j - magOfState sizes w₁ j := by
      rw [magOfState_def, magOfState_def, ← sub_div]
      exact div_nonneg (by linarith [(Nat.cast_le (α := ℝ)).mpr hle]) (Nat.cast_nonneg _)
    rw [abs_of_nonneg (vecExpect_pow_magMatrix_magOfState_sub_nonneg hn hβ hpair t i),
      abs_of_nonneg hdiff_nn]
    exact (vecExpect_pow_magMatrix_magOfState_sub_le hn hβ hpair t i).trans_eq
      (mulVec_apply_of_eq_zero _ _ i j fun l hl ↦ by
        rw [magOfState_congr sizes (ho l hl), sub_self])
  rcases le_total (u₁ j) (u₀ j) with hle | hle
  · exact hcase hother hle
  · rw [abs_sub_comm, abs_sub_comm (magOfState sizes u₀ j)]
    exact hcase (fun l hl ↦ (hother l hl).symm) hle

/-- **Unconditional weighted $\ell^1$ contraction of expected magnetizations**
(`\thlabel{normcontraction}`, second inequality). -/
theorem sum_abs_perronLeftVec_mul_vecExpect_pow_magMatrix_sub_le {m : ℕ}
    {sizes : Fin m → ℕ} (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (s s' : MagState sizes) (t : ℕ) :
    ∑ i : Fin m, |perronLeftVec (partProp sizes) i *
          vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) -
        perronLeftVec (partProp sizes) i *
          vecExpect ((magMatrix sizes β ^ t) s') (fun u ↦ magOfState sizes u i)| ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        ∑ i : Fin m, |perronLeftVec (partProp sizes) i * magOfState sizes s i -
          perronLeftVec (partProp sizes) i * magOfState sizes s' i| := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  set a := perronLeftVec (partProp sizes)
  set A := contractionMatrix (partProp sizes) (totalVertices sizes) β
  set E : MagState sizes → Fin m → ℝ := fun w i ↦
    vecExpect ((magMatrix sizes β ^ t) w) (fun u ↦ magOfState sizes u i)
  let stateAt (k : ℕ) : MagState sizes := fun l ↦ if l.1 < k then s' l else s l
  have htel (i : Fin m) : |a i * E s i - a i * E s' i| ≤
      ∑ j : Fin m, a i * |E (stateAt j.1) i - E (stateAt (j.1 + 1)) i| := by
    have h0 : stateAt 0 = s := by ext l; simp [stateAt]
    have hm_eq : stateAt m = s' := by ext l; simp [stateAt, l.2]
    have hsub : E s i - E s' i =
        ∑ k ∈ Finset.range m, (E (stateAt k) i - E (stateAt (k + 1)) i) := by
      rw [Finset.sum_range_sub' (fun k ↦ E (stateAt k) i) m, h0, hm_eq]
    have ha_nn := (perronLeftVec_pos hp i).le
    rw [← mul_sub, abs_mul, abs_of_nonneg ha_nn, hsub, ← Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha_nn
  have hstep (j i : Fin m) : |E (stateAt j.1) i - E (stateAt (j.1 + 1)) i| ≤
      (A ^ t) i j * |magOfState sizes s j - magOfState sizes s' j| := by
    have hother (l : Fin m) (hl : l ≠ j) : stateAt j.1 l = stateAt (j.1 + 1) l := by
      by_cases hlt : l.1 < j.1
      · simp only [stateAt, hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
      · have hlt' : ¬ l.1 < j.1 + 1 := by have := Fin.val_ne_of_ne hl; omega
        simp only [stateAt, hlt, hlt', ↓reduceIte]
    refine (abs_vecExpect_pow_magMatrix_sub_le_coord hn hβ hother t i).trans_eq ?_
    exact congrArg ((A ^ t) i j * ·) (by
      rw [magOfState_congr sizes (show stateAt j.1 j = s j by simp [stateAt]),
        magOfState_congr sizes (show stateAt (j.1 + 1) j = s' j by simp [stateAt])])
  calc ∑ i : Fin m, |a i * E s i - a i * E s' i|
      ≤ ∑ j : Fin m, ∑ i : Fin m, a i * |E (stateAt j.1) i - E (stateAt (j.1 + 1)) i| :=
        (Finset.sum_le_sum fun i _ ↦ htel i).trans_eq Finset.sum_comm
    _ ≤ ∑ j : Fin m, (a ᵥ* A ^ t) j * |magOfState sizes s j - magOfState sizes s' j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hstep j i) (perronLeftVec_pos hp i).le
    _ = perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
          ∑ j : Fin m, |a j * magOfState sizes s j - a j * magOfState sizes s' j| := by
        rw [perronLeftVec_vecMul_pow_contractionMatrix hm hp (totalVertices sizes) β t,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
          abs_of_nonneg (perronLeftVec_pos hp j).le]; ring

/-- Blockwise comparability predicate: within every part $J_i$, either $\sigma|_{J_i} \le
\sigma'|_{J_i}$ or $\sigma'|_{J_i} \le \sigma|_{J_i}$. -/
def IsBlockComparable {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) : Prop :=
  ∀ i : Fin m, (∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, v⟩) ∨
    (∀ v : Fin (sizes i), σ' ⟨i, v⟩ ≤ σ ⟨i, v⟩)
theorem isBlockComparable_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    IsBlockComparable sizes σ σ' = ∀ i : Fin m, (∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, v⟩) ∨
      (∀ v : Fin (sizes i), σ' ⟨i, v⟩ ≤ σ ⟨i, v⟩) := by rfl
@[simp, grind =]
theorem isBlockComparable_iff {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    IsBlockComparable sizes σ σ' ↔ ∀ i : Fin m, (∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, v⟩) ∨
      (∀ v : Fin (sizes i), σ' ⟨i, v⟩ ≤ σ ⟨i, v⟩) := by rfl
theorem isBlockComparable_of_le {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes}
    (hle : σ ≤ σ') : IsBlockComparable sizes σ σ' := fun i ↦ Or.inl fun v ↦ hle ⟨i, v⟩
/-- Canonical magnetization representatives are blockwise comparable for all `s, s'`. -/
theorem isBlockComparable_canonConfigOfMagState {m : ℕ} (sizes : Fin m → ℕ)
    (s s' : MagState sizes) :
    IsBlockComparable sizes (canonConfigOfMagState sizes s) (canonConfigOfMagState sizes s') := by
  intro i; rcases le_total (s i).1 (s' i).1 with hle | hle
  · refine Or.inl fun v ↦ ?_; simp only [canonConfigOfMagState_def]
    by_cases hv : v.1 < (s i).1
    · simp [hv, lt_of_lt_of_le hv hle]
    · simp [hv]
  · refine Or.inr fun v ↦ ?_; simp only [canonConfigOfMagState_def]
    by_cases hv : v.1 < (s' i).1
    · simp [hv, lt_of_lt_of_le hv hle]
    · simp [hv]
private lemma blockMag_sub_eq_of_block_le {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes}
    {i : Fin m} (hle : ∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, v⟩) :
    blockMag sizes σ' i - blockMag sizes σ i =
      (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) := by
  rw [blockMag_def, blockMag_def, ← sub_div, ← Finset.sum_sub_distrib, div_mul_eq_mul_div]; congr 1
  have hterm (v : Fin (sizes i)) : isingSpin (σ' ⟨i, v⟩) - isingSpin (σ ⟨i, v⟩) =
      if σ ⟨i, v⟩ ≠ σ' ⟨i, v⟩ then (2 : ℝ) else 0 := by
    have hv := hle v; cases h1 : σ ⟨i, v⟩ <;> cases h2 : σ' ⟨i, v⟩
    · simp
    · norm_num
    · rw [h1, h2] at hv; exact Bool.noConfusion (hv rfl)
    · simp
  simp only [hterm, blockHammingDist_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero]; ring
private lemma abs_blockMag_sub_eq_of_isBlockComparable {m : ℕ} (sizes : Fin m → ℕ)
    {σ σ' : Config sizes} (hcomp : IsBlockComparable sizes σ σ') (i : Fin m) :
    |blockMag sizes σ i - blockMag sizes σ' i| =
      (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) := by
  have hnn : 0 ≤ (2 / (totalVertices sizes : ℝ)) * (blockHammingDist sizes i σ σ' : ℝ) :=
    mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rcases hcomp i with hle | hle
  · rw [abs_sub_comm, blockMag_sub_eq_of_block_le sizes hle, abs_of_nonneg hnn]
  · rw [blockMag_sub_eq_of_block_le sizes hle, blockHammingDist_comm, abs_of_nonneg hnn]

/-- **Weighted $\ell^1$ magnetization contraction via block Hamming distance**. -/
theorem vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le_hamming {m : ℕ}
    {sizes : Fin m → ℕ} (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (σ σ' : Config sizes) (t : ℕ) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ ∑ i : Fin m, |perronLeftVec (partProp sizes) i * blockMag sizes q.1 i -
          perronLeftVec (partProp sizes) i * blockMag sizes q.2 i|) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        ((2 / (totalVertices sizes : ℝ)) *
          ∑ i : Fin m, perronLeftVec (partProp sizes) i * (blockHammingDist sizes i σ σ' : ℝ)) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hK := ((isStochasticMatrix_monotoneCouplingMatrix hn β).pow t).nonneg
  have hpt (q : Config sizes × Config sizes) :
      (∑ i : Fin m, |perronLeftVec (partProp sizes) i * blockMag sizes q.1 i -
          perronLeftVec (partProp sizes) i * blockMag sizes q.2 i|) ≤
        (2 / (totalVertices sizes : ℝ)) * ∑ i : Fin m,
          perronLeftVec (partProp sizes) i * (blockHammingDist sizes i q.1 q.2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have ha_nn := (perronLeftVec_pos hp i).le
    rw [← mul_sub, abs_mul, abs_of_nonneg ha_nn, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (abs_blockMag_sub_le_blockHammingDist sizes q.1 q.2 i) ha_nn
  calc vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
          (fun q ↦ ∑ i : Fin m, |perronLeftVec (partProp sizes) i * blockMag sizes q.1 i -
            perronLeftVec (partProp sizes) i * blockMag sizes q.2 i|)
      ≤ (2 / (totalVertices sizes : ℝ)) *
          vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ')) (fun q ↦ ∑ i : Fin m,
            perronLeftVec (partProp sizes) i * (blockHammingDist sizes i q.1 q.2 : ℝ)) := by
        rw [← vecExpect_smul_right, vecExpect_apply, vecExpect_apply]
        exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt q) (hK (σ, σ') q)
    _ ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
          ((2 / (totalVertices sizes : ℝ)) * ∑ i : Fin m,
            perronLeftVec (partProp sizes) i * (blockHammingDist sizes i σ σ' : ℝ)) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (vecExpect_pow_monotoneCouplingMatrix_sum_perronLeftVec_le hm hpos hβ σ σ' t)
          (div_nonneg zero_le_two (Nat.cast_nonneg _))

/-- **Weighted $\ell^1$ magnetization contraction for blockwise comparable configurations**
(`\thlabel{normcontraction}`, first inequality repaired with `IsBlockComparable sizes σ σ'`). -/
theorem vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le {m : ℕ}
    {sizes : Fin m → ℕ} (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    {σ σ' : Config sizes} (hcomp : IsBlockComparable sizes σ σ') (t : ℕ) :
    vecExpect ((monotoneCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ ∑ i : Fin m, |perronLeftVec (partProp sizes) i * blockMag sizes q.1 i -
          perronLeftVec (partProp sizes) i * blockMag sizes q.2 i|) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        ∑ i : Fin m, |perronLeftVec (partProp sizes) i * blockMag sizes σ i -
          perronLeftVec (partProp sizes) i * blockMag sizes σ' i| := by
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  refine (vecExpect_pow_monotoneCouplingMatrix_weightedMagDiff_le_hamming
    hm hpos hβ σ σ' t).trans_eq ?_
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (perronLeftVec_pos hp i).le,
    abs_blockMag_sub_eq_of_isBlockComparable sizes hcomp i]; ring
private lemma monotoneSiteStep_update_true_pos {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v : Fin (sizes i)) :
    0 < monotoneSiteStep sizes β σ σ' i v
      (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) := by
  rw [monotoneSiteStep_def]
  have h12 : (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) ≠
      (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ false) :=
    fun h ↦ by simpa using congrFun (Prod.mk.inj h).2 ⟨i, v⟩
  have h13 : (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) ≠
      (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ true) :=
    fun h ↦ by simpa using congrFun (Prod.mk.inj h).1 ⟨i, v⟩
  have h14 : (Function.update σ ⟨i, v⟩ true, Function.update σ' ⟨i, v⟩ true) ≠
      (Function.update σ ⟨i, v⟩ false, Function.update σ' ⟨i, v⟩ false) :=
    fun h ↦ by simpa using congrFun (Prod.mk.inj h).1 ⟨i, v⟩
  simp only [↓reduceIte, h12, h13, h14, add_zero]
  exact lt_min (rPlus_pos β _) (rPlus_pos β _)

/-- **Counterexample to the unguarded first inequality of `\thlabel{normcontraction}`** on
$K_{2, 2}$ at $\beta = 1 < \beta_{\mathrm{cr}} = 2$. -/
theorem exists_counterexample_normcontraction_incomparable :
    totalVertices ![2, 2] = 4 ∧ (∀ i : Fin 2, partProp ![2, 2] i = 1 / 2) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < betaCr (partProp ![2, 2]) ∧
      ∃ σ σ' : Config ![2, 2], ¬ IsBlockComparable ![2, 2] σ σ' ∧
        configToMagState ![2, 2] σ = configToMagState ![2, 2] σ' ∧
        (∑ i : Fin 2, |perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] σ i -
          perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] σ' i|) = 0 ∧
        0 < vecExpect ((monotoneCouplingMatrix ![2, 2] 1 ^ 1) (σ, σ'))
          (fun q ↦ ∑ i : Fin 2, |perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] q.1 i -
            perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] q.2 i|) := by
  have hn4 : totalVertices ![2, 2] = 4 := by simp [totalVertices_def, Fin.sum_univ_two]
  have hp : ∀ i : Fin 2, partProp ![2, 2] i = 1 / 2 := fun i ↦ by
    rw [partProp_def, hn4]; fin_cases i <;> norm_num
  have hp_pos : ∀ i : Fin 2, 0 < partProp ![2, 2] i := fun i ↦ by rw [hp i]; norm_num
  have hcr : (2 : ℝ) ≤ betaCr (partProp ![2, 2]) := by
    have h := div_sub_one_le_betaCr (by omega) hp_pos (sum_partProp_eq_one (by rw [hn4]; omega))
    norm_num at h; exact h
  refine ⟨hn4, hp, zero_lt_one, by linarith, ?_⟩
  let σ : Config ![2, 2] := fun u ↦ decide (u.2.1 = 0)
  let σ' : Config ![2, 2] := fun u ↦ if u.1 = 0 then decide (u.2.1 = 1) else decide (u.2.1 = 0)
  have hnot_comp : ¬ IsBlockComparable ![2, 2] σ σ' := by
    rw [isBlockComparable_iff]; push Not
    exact ⟨0, ⟨(0 : Fin 2), by decide⟩, ⟨(1 : Fin 2), by decide⟩⟩
  have hmag : configToMagState ![2, 2] σ = configToMagState ![2, 2] σ' := by
    ext i; fin_cases i <;> decide
  have hbm_eq (i : Fin 2) : blockMag ![2, 2] σ i = blockMag ![2, 2] σ' i := by
    rw [← magOfState_configToMagState, ← magOfState_configToMagState, hmag]
  refine ⟨σ, σ', hnot_comp, hmag,
    Finset.sum_eq_zero fun i _ ↦ by rw [hbm_eq i, sub_self, abs_zero], ?_⟩
  rw [pow_one, vecExpect_apply]
  let v₀ : Fin (![2, 2] 0) := ⟨0, by decide⟩
  set q₀ : Config ![2, 2] × Config ![2, 2] :=
    (Function.update σ ⟨0, v₀⟩ true, Function.update σ' ⟨0, v₀⟩ true)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun q _ ↦ mul_nonneg (monotoneCouplingMatrix_nonneg ![2, 2] 1 (σ, σ') q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ q₀))
  have hK_pos : 0 < monotoneCouplingMatrix ![2, 2] 1 (σ, σ') q₀ := by
    rw [monotoneCouplingMatrix_apply, hn4]; refine mul_pos (by norm_num) ?_
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun v _ ↦ monotoneSiteStep_nonneg ![2, 2] 1 σ σ' i v q₀)
      (Finset.mem_univ (0 : Fin 2)))
    exact lt_of_lt_of_le (monotoneSiteStep_update_true_pos ![2, 2] 1 σ σ' 0 v₀)
      (Finset.single_le_sum (fun v _ ↦ monotoneSiteStep_nonneg ![2, 2] 1 σ σ' 0 v q₀)
        (Finset.mem_univ v₀))
  have hg_pos : 0 < ∑ i : Fin 2, |perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] q₀.1 i -
      perronLeftVec (partProp ![2, 2]) i * blockMag ![2, 2] q₀.2 i| := by
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : Fin 2)))
    have ha0 : 0 < perronLeftVec (partProp ![2, 2]) 0 := perronLeftVec_pos hp_pos 0
    have hbm1 : blockMag ![2, 2] q₀.1 0 = blockMag ![2, 2] σ 0 := by
      dsimp only [q₀]
      rw [blockMag_update_eq ![2, 2] σ 0 v₀ true, (show σ ⟨0, v₀⟩ = true by decide)]; ring
    have hbm2 : blockMag ![2, 2] q₀.2 0 = blockMag ![2, 2] σ 0 + 1 / 2 := by
      dsimp only [q₀]
      rw [blockMag_update_eq ![2, 2] σ' 0 v₀ true, ← hbm_eq 0,
        (show σ' ⟨0, v₀⟩ = false by decide), hn4]; norm_num
    rw [hbm1, hbm2, ← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_pos ha0 (by norm_num)
  exact mul_pos hK_pos hg_pos
end NormContraction

/-! ### 6. Variational characterization of `betaCr` (Remark at line 1134) -/

section VariationalBetaCr

private lemma quad_denom_eq_sum_offDiag {m : ℕ} (p v : Fin m → ℝ) :
    (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (v i * p i) * (v j * p j) := by
  rw [sq, Finset.sum_mul]
  have hsplit (i : Fin m) : (v i * p i) * ∑ j : Fin m, v j * p j =
      v i ^ 2 * p i ^ 2 + ∑ j ∈ Finset.univ.erase i, (v i * p i) * (v j * p j) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1; ring
  simp_rw [hsplit, Finset.sum_add_distrib]; ring

/-- For `p > 0` and `v ≥ 0`, `(∑ i, v i * p i)^2 - ∑ i, v i^2 * p i^2 > 0` iff `v` has at least two
strictly positive coordinates. -/
theorem quad_denom_pos_iff_exists_ne_pos {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 < (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2 ↔
      ∃ i j : Fin m, i ≠ j ∧ 0 < v i ∧ 0 < v j := by
  rw [quad_denom_eq_sum_offDiag]
  have hnn (i j : Fin m) : 0 ≤ (v i * p i) * (v j * p j) :=
    mul_nonneg (mul_nonneg (hv i) (hp i).le) (mul_nonneg (hv j) (hp j).le)
  constructor
  · intro hpos; by_contra hno; push Not at hno
    have hzero : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (v i * p i) * (v j * p j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        by_cases hvi : 0 < v i
        · simp [le_antisymm (hno i j hij hvi) (hv j)]
        · simp [le_antisymm (not_lt.mp hvi) (hv i)]
    linarith
  · rintro ⟨i, j, hij, hvi, hvj⟩
    have hinner : 0 < ∑ k ∈ Finset.univ.erase i, (v i * p i) * (v k * p k) :=
      lt_of_lt_of_le (mul_pos (mul_pos hvi (hp i)) (mul_pos hvj (hp j)))
        (Finset.single_le_sum (fun k _ ↦ hnn i k)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    exact lt_of_lt_of_le hinner
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnn k l) (Finset.mem_univ i))

/-- **Variational lower bound for `betaCr`** (Remark at line 1134 in `arXiv:2102.05279`). -/
theorem betaCr_le_quad_ratio_of_pos {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) {v : Fin m → ℝ}
    (hden : 0 < (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) :
    betaCr p ≤ (∑ i : Fin m, v i ^ 2 * p i) /
      ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set M := symContractionMatrix p 1 1
  have hroot : Matrix.perronRoot M = invBetaCr p := by
    rw [perronRoot_symContractionMatrix (by omega) le_rfl zero_le_one hp, perronEigenvalue_def]
    ring
  let w : Fin m → ℝ := fun i ↦ v i * Real.sqrt (p i)
  have hw_dot : w ⬝ᵥ w = ∑ i : Fin m, v i ^ 2 * p i := by
    simp only [w, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (v i * Real.sqrt (p i)) * (v i * Real.sqrt (p i))
        = v i ^ 2 * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
      _ = v i ^ 2 * p i := by rw [Real.mul_self_sqrt (hp i).le]
  have hwMw : w ⬝ᵥ (M *ᵥ w) =
      (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2 := by
    rw [quad_denom_eq_sum_offDiag]
    simp only [w, M, dotProduct, Matrix.mulVec, symContractionMatrix_apply, Nat.cast_one, div_one,
      sub_self, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte, Real.sqrt_mul (hp i).le]
    calc (v i * Real.sqrt (p i)) * ((Real.sqrt (p i) * Real.sqrt (p j)) * (v j * Real.sqrt (p j)))
        = (v i * (Real.sqrt (p i) * Real.sqrt (p i))) *
            (v j * (Real.sqrt (p j) * Real.sqrt (p j))) := by ring
      _ = (v i * p i) * (v j * p j) := by
          rw [Real.mul_self_sqrt (hp i).le, Real.mul_self_sqrt (hp j).le]
  have hray :=
    (isHermitian_symContractionMatrix p 1 1).dotProduct_mulVec_le_perronRoot_mul_dotProduct w
  rw [hwMw, hw_dot, hroot, invBetaCr_eq_inv_betaCr hm hp, inv_mul_eq_div,
    le_div_iff₀ (betaCr_pos hm hp)] at hray
  rw [le_div_iff₀ hden]; linarith
/-- **Exact variational attainment of `betaCr` at `perronLeftVec p`** (Remark at line 1134). -/
theorem isLeast_quad_ratio_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    IsLeast {r : ℝ | ∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i) ∧
        0 < (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2 ∧
        r = (∑ i : Fin m, v i ^ 2 * p i) /
          ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2)} (betaCr p) := by
  refine ⟨⟨perronLeftVec p, fun i ↦ (perronLeftVec_pos hp i).le, quad_denom_pos hm hp,
    betaCr_eq_quad_ratio hm hp⟩, ?_⟩
  rintro r ⟨v, -, hden, rfl⟩; exact betaCr_le_quad_ratio_of_pos hm hp hden
end VariationalBetaCr
end Papers.arxiv_2102_05279
