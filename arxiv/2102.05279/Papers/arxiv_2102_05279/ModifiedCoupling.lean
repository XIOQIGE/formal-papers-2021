module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.ModifiedMatching

/-!
# Modified Monotone Coupling and Hybrid Coupling Contraction

Formalizes the unified hybrid coupling construction, marginal identities, Perron-weighted
one-step and $t$-step contraction bounds, and the modified monotone coupling (`modMonotoneMatrix`)
from Section 4 of Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on
complete multipartite graphs in the high temperature regime* (`arXiv:2102.05279`).

## Main declarations

- **Hybrid coupling**: `hybridMatrix`, `hybridMatrix_apply`, `sum_hybridMatrix_snd`,
  `sum_hybridMatrix_fst`, `isStochasticMatrix_hybridMatrix`,
  `abs_posSpinCount_diff_sub_le_two_of_hybrid`, `vecExpect_hybridMatrix_magDiffY_le`,
  `vecExpect_weightedMagDiffY_le_of_step`, `vecExpect_pow_weightedMagDiffY_le_of_step`.
- **Modified monotone coupling**: `modMonotoneMatrix`,
  `sum_modMonotoneMatrix_snd_eq_glauberMatrix`, `sum_modMonotoneMatrix_fst_eq_glauberMatrix`,
  `isStochasticMatrix_modMonotoneMatrix`, `vecExpect_modMonotoneMatrix_magDiffY_le`,
  `vecExpect_modMonotoneMatrix_weightedMagDiffY_le`,
  `vecExpect_pow_modMonotoneMatrix_weightedMagDiffY_le`,
  `vecExpect_pow_modMonotoneMatrix_weighted_blockMag_sub_le`.

## Source correspondence

`main.tex` (`arXiv:2102.05279`), Section `\label{section4}`:
modified monotone coupling (`\thlabel{normcontraction}`) and hybrid coupling contraction.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hybrid monotone/independent coupling and one-step contraction -/

section ModifiedMonotoneCoupling

private lemma sum_modMonotoneSiteStep_block_magDiffY_le {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {σ σ' : Config sizes} {f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))}
    (hf : IsModifiedMatching sizes σ σ' f) (k j : Fin m) :
    ∑ v : Fin (sizes k), ∑ q : Config sizes × Config sizes,
        modMonotoneSiteStep sizes β σ σ' k v (f k v) q.1 q.2 * magDiffY sizes q.1 q.2 j ≤
      if k = j then (totalVertices sizes : ℝ)⁻¹ *
        (((sizes j : ℝ) - 1) * magDiffY sizes σ σ' j +
          (sizes j : ℝ) * |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)|)
      else (totalVertices sizes : ℝ)⁻¹ * ((sizes k : ℝ) * magDiffY sizes σ σ' j) := by
  set r₁ := rPlus β (meanField sizes σ k); set r₂ := rPlus β (meanField sizes σ' k)
  have hw1 : 0 ≤ min r₁ r₂ := le_min (rPlus_pos β _).le (rPlus_pos β _).le
  have hw4 : 0 ≤ 1 - max r₁ r₂ := by
    linarith [max_le (rPlus_lt_one β (meanField sizes σ k)).le
      (rPlus_lt_one β (meanField sizes σ' k)).le]
  have hw_sum : min r₁ r₂ + max (r₁ - r₂) 0 + max (r₂ - r₁) 0 + (1 - max r₁ r₂) = 1 := by
    rcases le_total r₁ r₂ with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left h]; ring
  have hw_diff : max (r₁ - r₂) 0 + max (r₂ - r₁) 0 = |r₁ - r₂| := by
    rcases le_total r₁ r₂ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]; ring
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]
    let d (v : Fin (sizes k)) : ℝ :=
      ((posSpinCount sizes σ k : ℝ) - (posSpinCount sizes σ' k : ℝ)) -
        ((if σ ⟨k, v⟩ then 1 else 0) - (if σ' ⟨k, f k v⟩ then 1 else 0))
    have hper_v (v : Fin (sizes k)) : ∑ q : Config sizes × Config sizes,
        modMonotoneSiteStep sizes β σ σ' k v (f k v) q.1 q.2 * magDiffY sizes q.1 q.2 k ≤
          (totalVertices sizes : ℝ)⁻¹ * (|d v| + |r₁ - r₂|) := by
      simp_rw [modMonotoneSiteStep_eq_four]; rw [sum_fourOutcomeStep_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hupd (b₁ b₂ : Bool) :
          magDiffY sizes (Function.update σ ⟨k, v⟩ b₁) (Function.update σ' ⟨k, f k v⟩ b₂) k ≤
            |d v| + |(if b₁ then (1 : ℝ) else 0) - (if b₂ then 1 else 0)| := by
        rw [magDiffY_def, posSpinCount_update_real, posSpinCount_update_real]
        simp only [↓reduceIte]
        have heq : (posSpinCount sizes σ k : ℝ) +
              ((if b₁ then 1 else 0) - (if σ ⟨k, v⟩ then 1 else 0)) -
            ((posSpinCount sizes σ' k : ℝ) +
              ((if b₂ then 1 else 0) - (if σ' ⟨k, f k v⟩ then 1 else 0))) =
            d v + ((if b₁ then 1 else 0) - (if b₂ then 1 else 0)) := by dsimp only [d]; ring
        rw [heq]; exact abs_add_le _ _
      have hTT := mul_le_mul_of_nonneg_left (hupd true true) hw1
      have hTF := mul_le_mul_of_nonneg_left (hupd true false) (le_max_right (r₁ - r₂) 0)
      have hFT := mul_le_mul_of_nonneg_left (hupd false true) (le_max_right (r₂ - r₁) 0)
      have hFF := mul_le_mul_of_nonneg_left (hupd false false) hw4
      simp only [↓reduceIte, Bool.false_eq_true, sub_self, abs_zero, add_zero, sub_zero, abs_one,
        zero_sub, abs_neg] at hTT hTF hFT hFF
      have hlin : min r₁ r₂ * |d v| + max (r₁ - r₂) 0 * (|d v| + 1) +
          max (r₂ - r₁) 0 * (|d v| + 1) + (1 - max r₁ r₂) * |d v| = |d v| + |r₁ - r₂| := by
        linear_combination |d v| * hw_sum + hw_diff
      dsimp only; linarith
    have hsum_d : ∑ v : Fin (sizes k), |d v| = ((sizes k : ℝ) - 1) * magDiffY sizes σ σ' k := by
      have hs : ∑ v : Fin (sizes k), (if σ ⟨k, v⟩ then (1 : ℝ) else 0) =
          (posSpinCount sizes σ k : ℝ) := by rw [Finset.sum_boole, ← posSpinCount_eq_card_filter]
      have hs' : ∑ v : Fin (sizes k), (if σ' ⟨k, f k v⟩ then (1 : ℝ) else 0) =
          (posSpinCount sizes σ' k : ℝ) := by
        rw [Equiv.sum_comp (f k) (fun w ↦ if σ' ⟨k, w⟩ then (1 : ℝ) else 0),
          Finset.sum_boole, ← posSpinCount_eq_card_filter]
      by_cases heq : posSpinCount sizes σ k = posSpinCount sizes σ' k
      · have hd0 (v : Fin (sizes k)) : d v = 0 := by
          have hv := apply_eq_of_isModifiedMatching_of_posSpinCount_eq hf heq v
          dsimp only [d]; rw [heq, hv]; ring
        simp [hd0, magDiffY_def, heq]
      · let ξ : ℝ := if posSpinCount sizes σ' k ≤ posSpinCount sizes σ k then 1 else -1
        have hdv (v : Fin (sizes k)) : |d v| = ξ * d v := by
          have hb :
              |(if σ ⟨k, v⟩ then (1 : ℝ) else 0) - (if σ' ⟨k, f k v⟩ then 1 else 0)| ≤ 1 := by
            cases σ ⟨k, v⟩ <;> cases σ' ⟨k, f k v⟩ <;> norm_num
          have hbd := abs_le.mp hb
          by_cases hle : posSpinCount sizes σ' k ≤ posSpinCount sizes σ k
          · have hlt : (posSpinCount sizes σ' k : ℝ) + 1 ≤ (posSpinCount sizes σ k : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm heq))
            simp only [ξ, hle, ↓reduceIte, one_mul]; exact abs_of_nonneg (by dsimp [d]; linarith)
          · have hgt : (posSpinCount sizes σ k : ℝ) + 1 ≤ (posSpinCount sizes σ' k : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hle)
            simp only [ξ, hle, ↓reduceIte, neg_one_mul]
            exact abs_of_nonpos (by dsimp [d]; linarith)
        simp_rw [hdv]; rw [← Finset.mul_sum]; dsimp only [d]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_sub_distrib, hs, hs', magDiffY_def]
        dsimp only [ξ]; split_ifs with hle
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]; ring
        · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hle)))]; ring
    refine (Finset.sum_le_sum fun v _ ↦ hper_v v).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_d, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · simp only [hkj, ↓reduceIte]; have hjk : j ≠ k := Ne.symm hkj
    have hper_v (v : Fin (sizes k)) : ∑ q : Config sizes × Config sizes,
        modMonotoneSiteStep sizes β σ σ' k v (f k v) q.1 q.2 * magDiffY sizes q.1 q.2 j =
          (totalVertices sizes : ℝ)⁻¹ * magDiffY sizes σ σ' j := by
      simp_rw [modMonotoneSiteStep_eq_four]; rw [sum_fourOutcomeStep_mul]; dsimp only
      have hupd (b₁ b₂ : Bool) : magDiffY sizes
          (Function.update σ ⟨k, v⟩ b₁) (Function.update σ' ⟨k, f k v⟩ b₂) j =
            magDiffY sizes σ σ' j := by
        rw [magDiffY_def, magDiffY_def, posSpinCount_update_real, posSpinCount_update_real]
        simp [hjk]
      simp only [hupd, ← add_mul]; rw [hw_sum, one_mul]
    simp_rw [hper_v]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

private lemma rPlus_meanField_diff_le_contraction {m : ℕ} {sizes : Fin m → ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) (j : Fin m) :
    (1 - 1 / (totalVertices sizes : ℝ)) * magDiffY sizes σ σ' j +
        partProp sizes j * |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)| ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') j := by
  have hr : |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)| ≤
      (β / (totalVertices sizes : ℝ)) * ∑ l ∈ Finset.univ.erase j, magDiffY sizes σ σ' l := by
    refine (abs_rPlus_sub_rPlus_le β _ _).trans ?_
    rw [abs_of_nonneg hβ, meanField_def, meanField_def, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
    simp_rw [abs_blockMag_sub_eq_two_mul_magDiffY_div]
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left hr (partProp_nonneg sizes j)
  have hmat : (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ
        magDiffY sizes σ σ') j = (1 - 1 / (totalVertices sizes : ℝ)) * magDiffY sizes σ σ' j +
        partProp sizes j * ((β / (totalVertices sizes : ℝ)) *
          ∑ l ∈ Finset.univ.erase j, magDiffY sizes σ σ' l) := by
    simp only [Matrix.mulVec, dotProduct, contractionMatrix_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp only [↓reduceIte]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [(Finset.ne_of_mem_erase hl).symm, ↓reduceIte]; ring
  rw [hmat]; linarith

/-- Hybrid Markov coupling matrix: modified monotone updates on `(B σ σ')ᶜ` and independent
two-site heat-bath updates on `B σ σ'`. -/
noncomputable def hybridMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (B : Config sizes → Config sizes → Finset (Fin m)) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p q ↦
    (∑ i ∈ (B p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
    ((∑ i ∈ B p.1 p.2, sizes i : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ B p.1 p.2, ∑ v : Fin (sizes i), ∑ j ∈ B p.1 p.2, ∑ w : Fin (sizes j),
        indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2

theorem hybridMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (B : Config sizes → Config sizes → Finset (Fin m)) :
    hybridMatrix sizes β B = Matrix.of fun p q ↦
      (∑ i ∈ (B p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
        modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
      ((∑ i ∈ B p.1 p.2, sizes i : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ B p.1 p.2, ∑ v : Fin (sizes i), ∑ j ∈ B p.1 p.2, ∑ w : Fin (sizes j),
          indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2 := by rfl

@[simp, grind =]
theorem hybridMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (B : Config sizes → Config sizes → Finset (Fin m)) (p q : Config sizes × Config sizes) :
    hybridMatrix sizes β B p q =
      (∑ i ∈ (B p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
        modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
      ((∑ i ∈ B p.1 p.2, sizes i : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ B p.1 p.2, ∑ v : Fin (sizes i), ∑ j ∈ B p.1 p.2, ∑ w : Fin (sizes j),
          indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2 := by rfl

private lemma sum_double_indepSiteStep {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (B : Finset (Fin m)) (σ σ' τ τ' : Config sizes) :
    (∑ i ∈ B, ∑ v : Fin (sizes i), ∑ j ∈ B, ∑ w : Fin (sizes j),
        indepSiteStep sizes β σ σ' i j v w τ τ') =
      ∑ u₁ ∈ ((B.sigma fun _ ↦ Finset.univ) : Finset (MultipartiteVertex sizes)),
        ∑ u₂ ∈ ((B.sigma fun _ ↦ Finset.univ) : Finset (MultipartiteVertex sizes)),
          indepSiteStep sizes β σ σ' u₁.1 u₂.1 u₁.2 u₂.2 τ τ' := by
  have h1 (i : Fin m) (v : Fin (sizes i)) :
      (∑ j ∈ B, ∑ w : Fin (sizes j), indepSiteStep sizes β σ σ' i j v w τ τ') =
        ∑ u₂ ∈ ((B.sigma fun _ ↦ Finset.univ) : Finset (MultipartiteVertex sizes)),
          indepSiteStep sizes β σ σ' i u₂.1 v u₂.2 τ τ' :=
    Finset.sum_sigma' B _ _
  simp_rw [h1]; exact Finset.sum_sigma' B _ _

/-- First-coordinate Glauber marginal identity for `hybridMatrix`. -/
theorem sum_hybridMatrix_snd {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    (β : ℝ) {B : Config sizes → Config sizes → Finset (Fin m)}
    (hB_pos : ∀ σ σ', ∀ i ∈ B σ σ', 0 < sizes i) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, hybridMatrix sizes β B (σ, σ') (τ, τ') = glauberMatrix sizes β σ τ := by
  let S_B : Finset (MultipartiteVertex sizes) := (B σ σ').sigma fun _ ↦ Finset.univ
  let st (i : Fin m) (v : Fin (sizes i)) : ℝ := (totalVertices sizes : ℝ)⁻¹ *
    ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0))
  simp only [hybridMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK : ∑ τ' : Config sizes, ∑ i ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β σ σ' i v (modifiedMatching sizes σ σ' i v) τ τ' =
        ∑ i ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes i), st i v := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ sum_modMonotoneSiteStep_snd sizes β σ σ' i v _ τ
  have hL : ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ)⁻¹ * ∑ τ' : Config sizes, ∑ i ∈ B σ σ',
      ∑ v : Fin (sizes i), ∑ j ∈ B σ σ', ∑ w : Fin (sizes j),
        indepSiteStep sizes β σ σ' i j v w τ τ' = ∑ i ∈ B σ σ', ∑ v : Fin (sizes i), st i v := by
    simp_rw [sum_double_indepSiteStep]; rw [Finset.sum_sigma' (B σ σ') (fun _ ↦ Finset.univ) st]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
    have hi₁ := (Finset.mem_sigma.mp hu₁).1
    have hcnt0 : ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (lt_of_lt_of_le (hB_pos σ σ' u₁.1 hi₁)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁))).ne'
    rw [Finset.sum_comm]; simp_rw [sum_indepSiteStep_snd]
    have hc : ∑ _u₂ ∈ S_B, st u₁.1 u₁.2 = ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) * st u₁.1 u₁.2 := by
      simp [S_B, Finset.sum_const, nsmul_eq_mul]
    rw [hc, inv_mul_cancel_left₀ hcnt0]
  rw [hK, hL, Finset.sum_compl_add_sum, glauberMatrix_eq_sum_siteUpdate hn β σ τ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Second-coordinate Glauber marginal identity for `hybridMatrix`. -/
theorem sum_hybridMatrix_fst {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    (β : ℝ) {B : Config sizes → Config sizes → Finset (Fin m)}
    (hB_pos : ∀ σ σ', ∀ i ∈ B σ σ', 0 < sizes i) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, hybridMatrix sizes β B (σ, σ') (τ, τ') = glauberMatrix sizes β σ' τ' := by
  let S_B : Finset (MultipartiteVertex sizes) := (B σ σ').sigma fun _ ↦ Finset.univ
  let st (j : Fin m) (w : Fin (sizes j)) : ℝ := (totalVertices sizes : ℝ)⁻¹ *
    ((if τ' = Function.update σ' ⟨j, w⟩ true then rPlus β (meanField sizes σ' j) else 0) +
      (if τ' = Function.update σ' ⟨j, w⟩ false then rMinus β (meanField sizes σ' j) else 0))
  simp only [hybridMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK : ∑ τ : Config sizes, ∑ i ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β σ σ' i v (modifiedMatching sizes σ σ' i v) τ τ' =
        ∑ i ∈ (B σ σ')ᶜ, ∑ w : Fin (sizes i), st i w := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [sum_modMonotoneSiteStep_fst]
    exact Fintype.sum_equiv (modifiedMatching sizes σ σ' i) _ _ fun _ ↦ rfl
  have hL : ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ)⁻¹ * ∑ τ : Config sizes, ∑ i ∈ B σ σ',
      ∑ v : Fin (sizes i), ∑ j ∈ B σ σ', ∑ w : Fin (sizes j),
        indepSiteStep sizes β σ σ' i j v w τ τ' = ∑ j ∈ B σ σ', ∑ w : Fin (sizes j), st j w := by
    simp_rw [sum_double_indepSiteStep]; rw [Finset.sum_sigma' (B σ σ') (fun _ ↦ Finset.univ) st]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
    have hj₂ := (Finset.mem_sigma.mp hu₂).1
    have hcnt0 : ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (lt_of_lt_of_le (hB_pos σ σ' u₂.1 hj₂)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₂))).ne'
    simp_rw [sum_indepSiteStep_fst]
    have hc : ∑ _u₁ ∈ S_B, st u₂.1 u₂.2 = ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) * st u₂.1 u₂.2 := by
      simp [S_B, Finset.sum_const, nsmul_eq_mul]
    rw [hc, inv_mul_cancel_left₀ hcnt0]
  rw [hK, hL, Finset.sum_compl_add_sum, glauberMatrix_eq_sum_siteUpdate hn β σ' τ', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- `hybridMatrix sizes β B` is a stochastic transition matrix whenever all `B`-parts are
nonempty. -/
theorem isStochasticMatrix_hybridMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {B : Config sizes → Config sizes → Finset (Fin m)}
    (hB_pos : ∀ σ σ', ∀ i ∈ B σ σ', 0 < sizes i) :
    IsStochasticMatrix (hybridMatrix sizes β B) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · simp only [hybridMatrix_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      modMonotoneSiteStep_nonneg sizes β _ _ _ _ _ _ _)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            indepSiteStep_nonneg sizes β _ _ _ _ _ _ _ _))
  · rw [Fintype.sum_prod_type]; simp_rw [sum_hybridMatrix_snd hn β hB_pos p.1 p.2]
    exact (isStochasticMatrix_glauberMatrix hn β).row_sum p.1

/-- Any positive-probability transition under `hybridMatrix` changes per-block spin count
difference by at most `2`. -/
theorem abs_posSpinCount_diff_sub_le_two_of_hybrid {m : ℕ} {sizes : Fin m → ℕ} {β : ℝ}
    {B : Config sizes → Config sizes → Finset (Fin m)} {σ σ' : Config sizes}
    {q : Config sizes × Config sizes} (hne : hybridMatrix sizes β B (σ, σ') q ≠ 0) (j : Fin m) :
    |((posSpinCount sizes q.1 j : ℝ) - (posSpinCount sizes q.2 j : ℝ)) -
        ((posSpinCount sizes σ j : ℝ) - (posSpinCount sizes σ' j : ℝ))| ≤ 2 := by
  have hex : ∃ u₁ u₂ : MultipartiteVertex sizes, ∃ b₁ b₂ : Bool,
      q.1 = Function.update σ u₁ b₁ ∧ q.2 = Function.update σ' u₂ b₂ := by
    by_contra hall; push Not at hall; apply hne
    simp only [hybridMatrix_apply]
    have hK : ∑ i ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes i),
        modMonotoneSiteStep sizes β σ σ' i v (modifiedMatching sizes σ σ' i v) q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        by_contra h0; rw [modMonotoneSiteStep_eq_four] at h0
        obtain ⟨b₁, b₂, h1, h2⟩ := exists_update_of_fourOutcomeStep_ne_zero h0
        exact hall ⟨i, v⟩ ⟨i, modifiedMatching sizes σ σ' i v⟩ b₁ b₂ h1 h2
    have hL : ∑ i ∈ B σ σ', ∑ v : Fin (sizes i), ∑ j ∈ B σ σ', ∑ w : Fin (sizes j),
        indepSiteStep sizes β σ σ' i j v w q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ by
          by_contra h0; rw [indepSiteStep_eq_four] at h0
          obtain ⟨b₁, b₂, h1, h2⟩ := exists_update_of_fourOutcomeStep_ne_zero h0
          exact hall ⟨i, v⟩ ⟨k, w⟩ b₁ b₂ h1 h2
    rw [hK, hL, mul_zero, add_zero]
  obtain ⟨⟨i₁, v₁⟩, ⟨i₂, v₂⟩, b₁, b₂, hq1, hq2⟩ := hex
  rw [hq1, hq2, posSpinCount_update_real, posSpinCount_update_real]
  set δ₁ : ℝ := if j = i₁ then (if b₁ then 1 else 0) - (if σ ⟨i₁, v₁⟩ then 1 else 0) else 0
  set δ₂ : ℝ := if j = i₂ then (if b₂ then 1 else 0) - (if σ' ⟨i₂, v₂⟩ then 1 else 0) else 0
  have h1 : |δ₁| ≤ 1 := by dsimp [δ₁]; split_ifs <;> cases b₁ <;> cases σ ⟨i₁, v₁⟩ <;> norm_num
  have h2 : |δ₂| ≤ 1 := by dsimp [δ₂]; split_ifs <;> cases b₂ <;> cases σ' ⟨i₂, v₂⟩ <;> norm_num
  have heq : ((posSpinCount sizes σ j : ℝ) + δ₁ - ((posSpinCount sizes σ' j : ℝ) + δ₂)) -
      ((posSpinCount sizes σ j : ℝ) - (posSpinCount sizes σ' j : ℝ)) = δ₁ - δ₂ := by ring
  rw [heq]; exact (abs_sub _ _).trans (by linarith)

/-- Componentwise expected `magDiffY` contraction under `hybridMatrix` when every block in
`B σ σ'` has spin-count discrepancy at least `2`. -/
theorem vecExpect_hybridMatrix_magDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β)
    {B : Config sizes → Config sizes → Finset (Fin m)}
    (hB_two : ∀ σ σ', ∀ i ∈ B σ σ', 2 ≤ magDiffY sizes σ σ' i)
    (σ σ' : Config sizes) (j : Fin m) :
    vecExpect (hybridMatrix sizes β B (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') j := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hB_pos : ∀ η η', ∀ i ∈ B η η', 0 < sizes i := fun η η' i hi ↦ by
    have h2 : (2 : ℝ) ≤ (sizes i : ℝ) := (hB_two η η' i hi).trans (magDiffY_le_sizes sizes η η' i)
    have : 2 ≤ sizes i := by exact_mod_cast h2
    omega
  by_cases hj : j ∈ B σ σ'
  · let D (η η' : Config sizes) : ℝ :=
      (posSpinCount sizes η j : ℝ) - (posSpinCount sizes η' j : ℝ)
    let ξ : ℝ := if 0 ≤ D σ σ' then 1 else -1
    have h2 : 2 ≤ |D σ σ'| := by dsimp only [D]; rw [← magDiffY_def]; exact hB_two σ σ' j hj
    have hsign_eq : vecExpect (hybridMatrix sizes β B (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) =
        ξ * vecExpect (hybridMatrix sizes β B (σ, σ')) (fun q ↦ D q.1 q.2) := by
      rw [vecExpect_apply, vecExpect_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases h0 : hybridMatrix sizes β B (σ, σ') q = 0
      · rw [h0, zero_mul, zero_mul, mul_zero]
      · have hdiff := abs_le.mp (abs_posSpinCount_diff_sub_le_two_of_hybrid h0 j)
        rw [magDiffY_def]
        change hybridMatrix sizes β B (σ, σ') q * |D q.1 q.2| =
          ξ * (hybridMatrix sizes β B (σ, σ') q * D q.1 q.2)
        by_cases hpos_D : 0 ≤ D σ σ'
        · have hge2 : 2 ≤ D σ σ' := by rwa [abs_of_nonneg hpos_D] at h2
          have hq_nn : 0 ≤ D q.1 q.2 := by dsimp only [D] at hge2 hdiff ⊢; linarith
          simp only [ξ, hpos_D, ↓reduceIte, abs_of_nonneg hq_nn, one_mul]
        · have hle2 : D σ σ' ≤ -2 := by rw [abs_of_neg (lt_of_not_ge hpos_D)] at h2; linarith
          have hq_np : D q.1 q.2 ≤ 0 := by dsimp only [D] at hle2 hdiff ⊢; linarith
          simp only [ξ, hpos_D, ↓reduceIte, abs_of_nonpos hq_np]; ring
    have hD_mag (η η' : Config sizes) :
        D η η' = ((totalVertices sizes : ℝ) / 2) * (blockMag sizes η j - blockMag sizes η' j) := by
      rw [blockMag_sub_eq_two_mul_posSpinCount_sub]; dsimp only [D]; field_simp [hn0]
    have hmarg_D : vecExpect (hybridMatrix sizes β B (σ, σ')) (fun q ↦ D q.1 q.2) =
        ((totalVertices sizes : ℝ) / 2) *
          (vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ j) -
            vecExpect (glauberMatrix sizes β σ') (fun τ' ↦ blockMag sizes τ' j)) := by
      simp_rw [hD_mag]; rw [vecExpect_apply, Fintype.sum_prod_type]; dsimp only
      simp_rw [← mul_assoc, mul_sub, Finset.sum_sub_distrib]
      have hfst_sum : ∑ x : Config sizes, ∑ y : Config sizes,
            hybridMatrix sizes β B (σ, σ') (x, y) *
              ((totalVertices sizes : ℝ) / 2) * blockMag sizes x j =
          ((totalVertices sizes : ℝ) / 2) * vecExpect (glauberMatrix sizes β σ)
            (fun τ ↦ blockMag sizes τ j) := by
        rw [vecExpect_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← sum_hybridMatrix_snd hn β hB_pos σ σ' x, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsnd_sum : ∑ x : Config sizes, ∑ y : Config sizes,
            hybridMatrix sizes β B (σ, σ') (x, y) *
              ((totalVertices sizes : ℝ) / 2) * blockMag sizes y j =
          ((totalVertices sizes : ℝ) / 2) * vecExpect (glauberMatrix sizes β σ')
            (fun τ' ↦ blockMag sizes τ' j) := by
        rw [Finset.sum_comm, vecExpect_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← sum_hybridMatrix_fst hn β hB_pos σ σ' y, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfst_sum, hsnd_sum, ← mul_sub]
    have hglauber (η : Config sizes) :
        vecExpect (glauberMatrix sizes β η) (fun τ ↦ blockMag sizes τ j) =
          (1 - 1 / (totalVertices sizes : ℝ)) * blockMag sizes η j +
            (1 / (totalVertices sizes : ℝ)) *
              (partProp sizes j * Real.tanh (β * meanField sizes η j)) := by
      have hd := vecExpect_glauberMatrix_blockMag_sub hn β η j
      have hrow := (isStochasticMatrix_glauberMatrix hn β).row_sum η
      rw [vecExpect_apply] at hd ⊢
      have hsub : ∑ τ : Config sizes, glauberMatrix sizes β η τ *
            (blockMag sizes τ j - blockMag sizes η j) =
          (∑ τ : Config sizes, glauberMatrix sizes β η τ * blockMag sizes τ j) -
            blockMag sizes η j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
      linarith
    rw [hsign_eq, hmarg_D, hglauber σ, hglauber σ']
    have hξD : ξ * D σ σ' = magDiffY sizes σ σ' j := by
      dsimp only [ξ, D]; rw [magDiffY_def]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have htanh : (Real.tanh (β * meanField sizes σ j) -
          Real.tanh (β * meanField sizes σ' j)) / 2 =
        rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j) := by
      rw [rPlus_def, rPlus_def]; ring
    have hξ_le : ξ * (rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)) ≤
        |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)| := by
      dsimp only [ξ]; split_ifs
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    have halg : ξ * (((totalVertices sizes : ℝ) / 2) *
          (((1 - 1 / (totalVertices sizes : ℝ)) * blockMag sizes σ j +
              (1 / (totalVertices sizes : ℝ)) *
                (partProp sizes j * Real.tanh (β * meanField sizes σ j))) -
            ((1 - 1 / (totalVertices sizes : ℝ)) * blockMag sizes σ' j +
              (1 / (totalVertices sizes : ℝ)) *
                (partProp sizes j * Real.tanh (β * meanField sizes σ' j))))) =
        (1 - 1 / (totalVertices sizes : ℝ)) * magDiffY sizes σ σ' j +
          partProp sizes j * (ξ * (rPlus β (meanField sizes σ j) -
            rPlus β (meanField sizes σ' j))) := by
      rw [← hξD, ← htanh, hD_mag]; field_simp [hn0]; ring
    rw [halg]
    linarith [mul_le_mul_of_nonneg_left hξ_le (partProp_nonneg sizes j),
      rPlus_meanField_diff_le_contraction hβ σ σ' j]
  · have hjK : j ∈ (B σ σ')ᶜ := Finset.mem_compl.mpr hj
    rw [vecExpect_apply]
    simp only [hybridMatrix_apply, add_mul, Finset.sum_add_distrib]
    have hK_swap : ∑ q : Config sizes × Config sizes,
          (∑ k ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes k),
            modMonotoneSiteStep sizes β σ σ' k v (modifiedMatching sizes σ σ' k v) q.1 q.2) *
            magDiffY sizes q.1 q.2 j =
        ∑ k ∈ (B σ σ')ᶜ, ∑ v : Fin (sizes k), ∑ q : Config sizes × Config sizes,
          modMonotoneSiteStep sizes β σ σ' k v (modifiedMatching sizes σ σ' k v) q.1 q.2 *
            magDiffY sizes q.1 q.2 j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hL_eval : ∑ q : Config sizes × Config sizes,
          (((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ)⁻¹ *
            ∑ i₁ ∈ B σ σ', ∑ v₁ : Fin (sizes i₁), ∑ i₂ ∈ B σ σ', ∑ v₂ : Fin (sizes i₂),
              indepSiteStep sizes β σ σ' i₁ i₂ v₁ v₂ q.1 q.2) * magDiffY sizes q.1 q.2 j =
        ∑ k ∈ B σ σ', (totalVertices sizes : ℝ)⁻¹ * ((sizes k : ℝ) * magDiffY sizes σ σ' j) := by
      let S_B : Finset (MultipartiteVertex sizes) := (B σ σ').sigma fun _ ↦ Finset.univ
      simp_rw [sum_double_indepSiteStep, mul_assoc]
      rw [← Finset.mul_sum]; simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
      change _ * ∑ u₁ ∈ S_B, ∑ u₂ ∈ S_B, ∑ q : Config sizes × Config sizes,
        indepSiteStep sizes β σ σ' u₁.1 u₂.1 u₁.2 u₂.2 q.1 q.2 * magDiffY sizes q.1 q.2 j = _
      rw [← Finset.sum_sigma' (B σ σ') (fun _ ↦ Finset.univ) (fun i₁ v₁ ↦ ∑ u₂ ∈ S_B,
        ∑ q : Config sizes × Config sizes,
          indepSiteStep sizes β σ σ' i₁ u₂.1 v₁ u₂.2 q.1 q.2 * magDiffY sizes q.1 q.2 j),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
      have hcnt0 : ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (lt_of_lt_of_le (hB_pos σ σ' i₁ hi₁)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁))).ne'
      have hj₁ : j ≠ i₁ := fun h ↦ hj (h ▸ hi₁)
      have hv₁ (v₁ : Fin (sizes i₁)) : ∑ u₂ ∈ S_B, ∑ q : Config sizes × Config sizes,
            indepSiteStep sizes β σ σ' i₁ u₂.1 v₁ u₂.2 q.1 q.2 * magDiffY sizes q.1 q.2 j =
          ((∑ i ∈ B σ σ', sizes i : ℕ) : ℝ) *
            ((totalVertices sizes : ℝ)⁻¹ * magDiffY sizes σ σ' j) := by
        have hu₂ : ∀ u₂ ∈ S_B, ∑ q : Config sizes × Config sizes,
            indepSiteStep sizes β σ σ' i₁ u₂.1 v₁ u₂.2 q.1 q.2 * magDiffY sizes q.1 q.2 j =
          (totalVertices sizes : ℝ)⁻¹ * magDiffY sizes σ σ' j := fun u₂ hu₂ ↦ by
            have hj₂ : j ≠ u₂.1 := fun h ↦ hj (h ▸ (Finset.mem_sigma.mp hu₂).1)
            simp_rw [indepSiteStep_eq_four]; rw [sum_fourOutcomeStep_mul]; dsimp only
            have hupd (b₁ b₂ : Bool) : magDiffY sizes (Function.update σ ⟨i₁, v₁⟩ b₁)
                (Function.update σ' ⟨u₂.1, u₂.2⟩ b₂) j = magDiffY sizes σ σ' j := by
              rw [magDiffY_def, magDiffY_def, posSpinCount_update_real, posSpinCount_update_real]
              simp [hj₁, hj₂]
            simp only [hupd]; congr 1
            linear_combination
              (rPlus β (meanField sizes σ i₁) + rMinus β (meanField sizes σ i₁)) *
                magDiffY sizes σ σ' j * rPlus_add_rMinus β (meanField sizes σ' u₂.1) +
              magDiffY sizes σ σ' j * rPlus_add_rMinus β (meanField sizes σ i₁)
        rw [Finset.sum_congr rfl hu₂]; simp [S_B, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hv₁]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hcnt0]
    rw [hK_swap, hL_eval]
    refine (add_le_add (Finset.sum_le_sum fun k _ ↦
      sum_modMonotoneSiteStep_block_magDiffY_le sizes β
        (isModifiedMatching_modifiedMatching sizes σ σ') k j) le_rfl).trans ?_
    rw [← Finset.add_sum_erase _ _ hjK]; simp only [↓reduceIte]
    have herase : ∑ k ∈ (B σ σ')ᶜ.erase j,
          (if k = j then (totalVertices sizes : ℝ)⁻¹ *
            (((sizes j : ℝ) - 1) * magDiffY sizes σ σ' j +
              (sizes j : ℝ) * |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)|)
          else (totalVertices sizes : ℝ)⁻¹ * ((sizes k : ℝ) * magDiffY sizes σ σ' j)) =
        ∑ k ∈ (B σ σ')ᶜ.erase j,
          (totalVertices sizes : ℝ)⁻¹ * ((sizes k : ℝ) * magDiffY sizes σ σ' j) :=
      Finset.sum_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hk h).elim
    have hunion : (B σ σ')ᶜ.erase j ∪ B σ σ' = Finset.univ.erase j := by
      ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ,
        and_true]
      by_cases hkj : k = j
      · subst hkj; simp [hj]
      · by_cases hkB : k ∈ B σ σ' <;> simp [hkj, hkB]
    have hdisj : Disjoint ((B σ σ')ᶜ.erase j) (B σ σ') :=
      Disjoint.mono_left (Finset.erase_subset j _) disjoint_compl_left
    have htot : (sizes j : ℝ) + ∑ k ∈ Finset.univ.erase j, (sizes k : ℝ) =
        (totalVertices sizes : ℝ) := by
      rw [totalVertices_def, Nat.cast_sum]
      exact Finset.add_sum_erase Finset.univ (fun k ↦ (sizes k : ℝ)) (Finset.mem_univ j)
    rw [herase, add_assoc, ← Finset.sum_union hdisj, hunion, ← Finset.mul_sum, ← Finset.sum_mul]
    refine (le_of_eq ?_).trans (rPlus_meanField_diff_le_contraction hβ σ σ' j)
    rw [partProp_def]
    have hsub : (sizes j : ℝ) - 1 + ∑ k ∈ Finset.univ.erase j, (sizes k : ℝ) =
        (totalVertices sizes : ℝ) - 1 := by linarith
    rw [show (totalVertices sizes : ℝ)⁻¹ *
          (((sizes j : ℝ) - 1) * magDiffY sizes σ σ' j +
            (sizes j : ℝ) * |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)|) +
          (totalVertices sizes : ℝ)⁻¹ *
            ((∑ k ∈ Finset.univ.erase j, (sizes k : ℝ)) * magDiffY sizes σ σ' j) =
        (totalVertices sizes : ℝ)⁻¹ *
          (((sizes j : ℝ) - 1 + ∑ k ∈ Finset.univ.erase j, (sizes k : ℝ)) *
            magDiffY sizes σ σ' j) +
          ((sizes j : ℝ) / (totalVertices sizes : ℝ)) *
            |rPlus β (meanField sizes σ j) - rPlus β (meanField sizes σ' j)| by ring,
      hsub]; field_simp [hn0]

private lemma vecExpect_pow_succ {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (t : ℕ) (p : α) (f : α → ℝ) :
    vecExpect ((M ^ (t + 1)) p) f = vecExpect (M p) (fun r ↦ vecExpect ((M ^ t) r) f) := by
  rw [pow_succ', vecExpect_apply, vecExpect_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vecExpect_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecExpect_pow_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (p : α) (f : α → ℝ) : vecExpect ((M ^ 0) p) f = f p := by
  rw [pow_zero, vecExpect_apply, Finset.sum_eq_single p _ fun h ↦ (h (Finset.mem_univ _)).elim]
  · simp
  · intro q _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]

private lemma vecExpect_const_mul {α : Type*} [Fintype α] (v : α → ℝ) (c : ℝ) (f : α → ℝ) :
    vecExpect v (fun x ↦ c * f x) = c * vecExpect v f := by
  simp only [vecExpect_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- One-step `weightedMagDiffY` contraction from componentwise `contractionMatrix` contraction. -/
theorem vecExpect_weightedMagDiffY_le_of_step {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ}
    {M : Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ}
    (h1 : ∀ σ σ' j, vecExpect (M (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') j)
    (σ σ' : Config sizes) :
    vecExpect (M (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β *
        weightedMagDiffY sizes σ σ' := by
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hlin : vecExpect (M (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) =
      ∑ j : Fin m, perronLeftVec (partProp sizes) j *
        vecExpect (M (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) := by
    simp only [vecExpect_apply, weightedMagDiffY_def, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]
  refine (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h1 σ σ' j) (perronLeftVec_pos hp j).le).trans_eq ?_
  change perronLeftVec (partProp sizes) ⬝ᵥ
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') = _
  rw [Matrix.dotProduct_mulVec, perronLeftVec_vecMul_contractionMatrix hm hp, smul_dotProduct,
    smul_eq_mul, weightedMagDiffY_def]; rfl

/-- $t$-step `weightedMagDiffY` contraction by iteration of a one-step contraction bound. -/
theorem vecExpect_pow_weightedMagDiffY_le_of_step {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    {M : Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ}
    (hM : IsStochasticMatrix M)
    (h1 : ∀ σ σ', vecExpect (M (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β * weightedMagDiffY sizes σ σ')
    (t : ℕ) (σ σ' : Config sizes) :
    vecExpect ((M ^ t) (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        weightedMagDiffY sizes σ σ' := by
  have hg_nn := perronEigenvalue_nonneg (partProp sizes)
    (Nat.succ_le_of_lt (totalVertices_pos hm hpos)) hβ
  induction t generalizing σ σ' with
  | zero => rw [vecExpect_pow_zero, pow_zero, one_mul]
  | succ t ih =>
    rw [vecExpect_pow_succ, vecExpect_apply]
    refine (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r.1 r.2)
      (hM.nonneg (σ, σ') r)).trans ?_
    simp_rw [← vecExpect_apply, vecExpect_const_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 σ σ') (pow_nonneg hg_nn t)

/-- Transition matrix of the *modified monotone coupling* with respect to `modifiedMatching`. -/
noncomputable def modMonotoneMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p q ↦ ∑ i : Fin m, ∑ v : Fin (sizes i),
    modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2

theorem modMonotoneMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    modMonotoneMatrix sizes β = Matrix.of fun p q ↦ ∑ i : Fin m, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2 := by rfl

@[simp, grind =]
theorem modMonotoneMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (p q : Config sizes × Config sizes) :
    modMonotoneMatrix sizes β p q = ∑ i : Fin m, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2 := by rfl

private lemma modMonotoneMatrix_eq_hybridMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    modMonotoneMatrix sizes β = hybridMatrix sizes β (fun _ _ ↦ ∅) := by
  ext p q; simp [modMonotoneMatrix_apply, hybridMatrix_apply]

theorem sum_modMonotoneMatrix_snd_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, modMonotoneMatrix sizes β (σ, σ') (τ, τ') = glauberMatrix sizes β σ τ :=
  modMonotoneMatrix_eq_hybridMatrix sizes β ▸
    sum_hybridMatrix_snd hn β (fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim) σ σ' τ

theorem sum_modMonotoneMatrix_fst_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, modMonotoneMatrix sizes β (σ, σ') (τ, τ') = glauberMatrix sizes β σ' τ' :=
  modMonotoneMatrix_eq_hybridMatrix sizes β ▸
    sum_hybridMatrix_fst hn β (fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim) σ σ' τ'

theorem isStochasticMatrix_modMonotoneMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsStochasticMatrix (modMonotoneMatrix sizes β) :=
  modMonotoneMatrix_eq_hybridMatrix sizes β ▸
    isStochasticMatrix_hybridMatrix hn β (fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim)

theorem vecExpect_modMonotoneMatrix_magDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) (j : Fin m) :
    vecExpect (modMonotoneMatrix sizes β (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') j :=
  modMonotoneMatrix_eq_hybridMatrix sizes β ▸ vecExpect_hybridMatrix_magDiffY_le hn hβ
    (fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim) σ σ' j

theorem vecExpect_modMonotoneMatrix_weightedMagDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) :
    vecExpect (modMonotoneMatrix sizes β (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β * weightedMagDiffY sizes σ σ' :=
  vecExpect_weightedMagDiffY_le_of_step hm hpos
    (vecExpect_modMonotoneMatrix_magDiffY_le (totalVertices_pos hm hpos) hβ) σ σ'

/-- **$t$-step `weightedMagDiffY` contraction for `modMonotoneMatrix`** (unconditional modified
coupling form of `\thlabel{normcontraction}` in `arXiv:2102.05279`). -/
theorem vecExpect_pow_modMonotoneMatrix_weightedMagDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (σ σ' : Config sizes) :
    vecExpect ((modMonotoneMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        weightedMagDiffY sizes σ σ' :=
  vecExpect_pow_weightedMagDiffY_le_of_step hm hpos hβ
    (isStochasticMatrix_modMonotoneMatrix (totalVertices_pos hm hpos) β)
    (vecExpect_modMonotoneMatrix_weightedMagDiffY_le hm hpos hβ) t σ σ'

/-- Normalized magnetization form of `vecExpect_pow_modMonotoneMatrix_weightedMagDiffY_le`. -/
theorem vecExpect_pow_modMonotoneMatrix_weighted_blockMag_sub_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (σ σ' : Config sizes) :
    vecExpect ((modMonotoneMatrix sizes β ^ t) (σ, σ')) (fun q ↦ ∑ i : Fin m,
        perronLeftVec (partProp sizes) i * |blockMag sizes q.1 i - blockMag sizes q.2 i|) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t * ∑ i : Fin m,
        perronLeftVec (partProp sizes) i * |blockMag sizes σ i - blockMag sizes σ' i| := by
  have hrew (η η' : Config sizes) : (∑ i : Fin m, perronLeftVec (partProp sizes) i *
        |blockMag sizes η i - blockMag sizes η' i|) =
      (2 / (totalVertices sizes : ℝ)) * weightedMagDiffY sizes η η' := by
    rw [weightedMagDiffY_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_blockMag_sub_eq_two_mul_magDiffY_div]; ring
  simp_rw [hrew, vecExpect_const_mul]
  linarith [mul_le_mul_of_nonneg_left
    (vecExpect_pow_modMonotoneMatrix_weightedMagDiffY_le hm hpos hβ t σ σ')
    (show 0 ≤ 2 / (totalVertices sizes : ℝ) by positivity)]

end ModifiedMonotoneCoupling

end Papers.arxiv_2102_05279
