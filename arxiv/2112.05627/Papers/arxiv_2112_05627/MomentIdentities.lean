module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2112_05627.DerangementBounds
public import Papers.arxiv_2112_05627.FirstMoment

import PaperLib.Combinatorics.Derangements.Rencontre
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Permanent Second-Moment Identities and Derangement Bounds

This module formalizes the permutation-pair expansion `(\ref{tn2})`, the exact pairwise
cross-moment identity `(\ref{r_first})`, the pairwise estimates `(\ref{r_12_est_ax})`, and the
weighted derangement-sum bounds `(\ref{del_5})` and `(\ref{del_low2})` from Section 2 of
`arXiv:2112.05627`.

## Main declarations

* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_perm_sq_eq_sum`: pairwise
  expansion of $\mathbb{E}[T_n^2]$.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_eq`: exact
  cross-moment identity `(\ref{r_first})` indexed by the agreement set $\sigma_1 \cap \sigma_2$.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_le` and
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.le_integral_permTerm_mul_permTerm`:
  pairwise upper and lower bounds `(\ref{r_12_est_ax})`.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_perm_sq_le` and
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.le_integral_perm_sq`: weighted derangement
  sum upper and lower bounds `(\ref{del_5})` and `(\ref{del_low2})`.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 2 (`\label{tn2}`, lines 458--519):
    `IsConstrainedRandomMatrix.integral_perm_sq_eq_sum`,
    `IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_eq`,
    `IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_le`,
    `IsConstrainedRandomMatrix.le_integral_permTerm_mul_permTerm`,
    `IsConstrainedRandomMatrix.integral_perm_sq_le`,
    `IsConstrainedRandomMatrix.le_integral_perm_sq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

section SecondMomentIdentities

namespace IsConstrainedRandomMatrix

private lemma integrable_X_permTerm_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) P := by
  have : IsProbabilityMeasure P := h.1
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) P := by
    have hm : Measurable
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ₁ * permTerm M σ₂) :=
      (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).mul
        (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
    exact (hm.aemeasurable.comp_aemeasurable h.2.2.1.aemeasurable).aestronglyMeasurable
  refine (MemLp.of_bound hmeas 1 ?_).integrable one_le_two
  filter_upwards [h.ae_entry_X_zero_or_one] with ω hω
  rw [Real.norm_eq_abs, abs_mul, permTerm_def, permTerm_def,
    Finset.abs_prod, Finset.abs_prod]
  have h1 : (∏ i : Fin n, |X ω i (σ₁ i)|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rcases hω i (σ₁ i) with hval | hval <;> simp [hval]
  have h2 : (∏ i : Fin n, |X ω i (σ₂ i)|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rcases hω i (σ₂ i) with hval | hval <;> simp [hval]
  have h2_nn : 0 ≤ ∏ i : Fin n, |X ω i (σ₂ i)| :=
    Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  calc (∏ i : Fin n, |X ω i (σ₁ i)|) * (∏ i : Fin n, |X ω i (σ₂ i)|)
      ≤ 1 * ∏ i : Fin n, |X ω i (σ₂ i)| := by gcongr
    _ = ∏ i : Fin n, |X ω i (σ₂ i)| := one_mul _
    _ ≤ 1 := h2

private lemma filter_union_pair_eq {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    (((Finset.univ.image fun j : Fin n ↦ (j, σ₁ j)) ∪
        (Finset.univ.image fun j : Fin n ↦ (j, σ₂ j))).filter fun p ↦ p.1 = i) =
      {(i, σ₁ i), (i, σ₂ i)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, hj⟩ | ⟨j, hj⟩, rfl⟩
    · left
      have hj' := Prod.ext_iff.mp hj
      dsimp only at hj'
      exact Prod.ext rfl (by rw [← hj'.1, hj'.2])
    · right
      have hj' := Prod.ext_iff.mp hj
      dsimp only at hj'
      exact Prod.ext rfl (by rw [← hj'.1, hj'.2])
  · rintro (h | h)
    · have h' := Prod.ext_iff.mp h
      exact ⟨Or.inl ⟨i, h.symm⟩, h'.1⟩
    · have h' := Prod.ext_iff.mp h
      exact ⟨Or.inr ⟨i, h.symm⟩, h'.1⟩

private lemma permTerm_Z_pair_eq_prod_union {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (∏ p ∈ (Finset.univ.image fun i : Fin n ↦ (i, σ₁ i)) ∪
        (Finset.univ.image fun i : Fin n ↦ (i, σ₂ i)),
      if σ₁ p.1 = σ₂ p.1 then (M p.1 p.2) ^ 2 else M p.1 p.2) =
      permTerm M σ₁ * permTerm M σ₂ := by
  classical
  let E : Finset (Fin n × Fin n) :=
    (Finset.univ.image fun i : Fin n ↦ (i, σ₁ i)) ∪
      (Finset.univ.image fun i : Fin n ↦ (i, σ₂ i))
  let F : Fin n × Fin n → ℝ := fun p ↦
    if σ₁ p.1 = σ₂ p.1 then (M p.1 p.2) ^ 2 else M p.1 p.2
  have hfib : ∏ p ∈ E, F p =
      ∏ i : Fin n, ∏ p ∈ E.filter (fun p ↦ p.1 = i), F p :=
    (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) F).symm
  change ∏ p ∈ E, F p = permTerm M σ₁ * permTerm M σ₂
  rw [hfib, permTerm_def, permTerm_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [filter_union_pair_eq σ₁ σ₂ i]
  by_cases hσ : σ₁ i = σ₂ i
  · have hpair : ({(i, σ₁ i), (i, σ₂ i)} : Finset (Fin n × Fin n)) = {(i, σ₁ i)} := by
      rw [hσ, Finset.pair_eq_singleton]
    rw [hpair, Finset.prod_singleton]
    simp [F, hσ, sq]
  · have hne : (i, σ₁ i) ≠ (i, σ₂ i) := fun hc ↦ hσ (congrArg Prod.snd hc)
    rw [Finset.prod_pair hne]
    simp [F, hσ]

private lemma Z_pair_indep_and_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂) P ∧
      ∫ ω, permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂ ∂P =
        ∏ i : Fin n,
          if σ₁ i = σ₂ i then ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P
          else (∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P) ^ 2 := by
  classical
  have : IsProbabilityMeasure P := h.1
  let F : Fin n × Fin n → Ω → ℝ := fun p ω ↦
    if σ₁ p.1 = σ₂ p.1 then (Z ω p.1 p.2) ^ 2 else Z ω p.1 p.2
  let E : Finset (Fin n × Fin n) :=
    (Finset.univ.image fun i : Fin n ↦ (i, σ₁ i)) ∪
      (Finset.univ.image fun i : Fin n ↦ (i, σ₂ i))
  have hF_meas : ∀ p : Fin n × Fin n, Measurable (F p) := fun p ↦ by
    by_cases hp : σ₁ p.1 = σ₂ p.1
    · simpa [F, hp] using (h.2.2.2.2.2.1 p.1 p.2).pow_const 2
    · simpa [F, hp] using h.2.2.2.2.2.1 p.1 p.2
  have hF_indep : iIndepFun F P := by
    refine h.2.2.2.2.1.comp (fun p x ↦ if σ₁ p.1 = σ₂ p.1 then x ^ 2 else x) fun p ↦ ?_
    by_cases hp : σ₁ p.1 = σ₂ p.1
    · simp only [hp, ↓reduceIte]; exact measurable_id.pow_const 2
    · simp only [hp, ↓reduceIte]; exact measurable_id
  have hF_int : ∀ p : Fin n × Fin n, Integrable (F p) P := fun p ↦ by
    by_cases hp : σ₁ p.1 = σ₂ p.1
    · simpa [F, hp] using h.integrable_Z_entry_sq p.1 p.2
    · simpa [F, hp] using h.integrable_Z_entry p.1 p.2
  have heq : (fun ω ↦ ∏ p ∈ E, F p ω) =
      fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂ := by
    ext ω
    exact permTerm_Z_pair_eq_prod_union (Z ω) σ₁ σ₂
  have hint_prod := integrable_finset_prod_of_iIndepFun hF_indep hF_meas hF_int E
  rw [heq] at hint_prod
  refine ⟨hint_prod, ?_⟩
  have hF_sub_indep : iIndepFun (fun p : E ↦ F p.1) P :=
    hF_indep.precomp Subtype.coe_injective
  have hF_sub_meas : ∀ p : E, AEStronglyMeasurable (F p.1) P :=
    fun p ↦ (hF_meas p.1).aestronglyMeasurable
  have hint_eq := hF_sub_indep.integral_fun_prod_eq_prod_integral hF_sub_meas
  have hprod1 : (fun ω ↦ ∏ p : E, F p.1 ω) =
      fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂ := by
    ext ω
    rw [Finset.prod_coe_sort E (fun p ↦ F p ω)]
    exact congrFun heq ω
  have hprod2 : (∏ p : E, ∫ ω, F p.1 ω ∂P) = ∏ p ∈ E, ∫ ω, F p ω ∂P :=
    Finset.prod_coe_sort E (fun p ↦ ∫ ω, F p ω ∂P)
  rw [hprod1, hprod2] at hint_eq
  rw [hint_eq]
  have hfib : ∏ p ∈ E, (∫ ω, F p ω ∂P) =
      ∏ i : Fin n, ∏ p ∈ E.filter (fun p ↦ p.1 = i), ∫ ω, F p ω ∂P :=
    (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [filter_union_pair_eq σ₁ σ₂ i]
  by_cases hσ : σ₁ i = σ₂ i
  · have hpair : ({(i, σ₁ i), (i, σ₂ i)} : Finset (Fin n × Fin n)) = {(i, σ₁ i)} := by
      rw [hσ, Finset.pair_eq_singleton]
    rw [hpair, Finset.prod_singleton]
    simp only [F, hσ, ↓reduceIte]
    exact h.integral_Z_entry_sq_eq i (σ₂ i)
  · have hne : (i, σ₁ i) ≠ (i, σ₂ i) := fun hc ↦ hσ (congrArg Prod.snd hc)
    rw [Finset.prod_pair hne]
    simp only [F, hσ, ↓reduceIte]
    rw [h.integral_Z_entry_eq i (σ₁ i), h.integral_Z_entry_eq i (σ₂ i), sq]

/-- Pairwise permutation product $R_{\sigma_1} R_{\sigma_2}$ is integrable under `P`. -/
theorem integrable_permTerm_mul_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂) P := by
  have hm : Measurable
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ₁ * permTerm M σ₂) :=
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).mul
      (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
  have hind : (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) ⟂ᵢ[P]
      (fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂) :=
    h.2.2.2.1.comp hm hm
  have hmul := hind.integrable_mul
    (integrable_X_permTerm_mul h σ₁ σ₂) (Z_pair_indep_and_integrable h σ₁ σ₂).1
  refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply, permTerm_hadamard]
  ring

/-- The squared permanent $T_n^2$ is integrable under `P`. -/
theorem integrable_perm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    Integrable (fun ω ↦ ((X ω ⊙ Z ω).permanent) ^ 2) P := by
  have heq : (fun ω ↦ ((X ω ⊙ Z ω).permanent) ^ 2) =
      fun ω ↦ ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ := by
    ext ω
    rw [sq, permanent_eq_sum_permTerm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun σ₁ _ ↦
    integrable_finsetSum Finset.univ fun σ₂ _ ↦ integrable_permTerm_mul_permTerm h σ₁ σ₂

/-- Pairwise expansion of the second moment $\mathbb{E}[T_n^2]$. -/
theorem integral_perm_sq_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P := by
  have heq : (fun ω ↦ ((X ω ⊙ Z ω).permanent) ^ 2) =
      fun ω ↦ ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ := by
    ext ω
    rw [sq, permanent_eq_sum_permTerm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq, integral_finsetSum Finset.univ fun σ₁ _ ↦
    integrable_finsetSum Finset.univ fun σ₂ _ ↦ integrable_permTerm_mul_permTerm h σ₁ σ₂]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  exact integral_finsetSum Finset.univ fun σ₂ _ ↦ integrable_permTerm_mul_permTerm h σ₁ σ₂

/-- **Exact pairwise cross-moment identity**:
for `2 ≤ n` and $S = \{i \mid \sigma_1(i) = \sigma_2(i)\}$ with $k = |S|$,
\[
  \mathbb{E}[R_{\sigma_1} R_{\sigma_2}] =
    \left(\frac{\mu_n}{n!}\right)^2 \left(\frac{\delta}{\nu^2}\right)^k
    \frac{n^n}{(n-1)^{n-k}} \frac{1}{\prod_{j \in S} r_j}
    \prod_{i \in S^c} \left(1 - \frac{1}{r_i}\right).
\] -/
theorem integral_permTerm_mul_permTerm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn2 : 2 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P (le_trans (by decide) hn2) r X Z)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let hn : 1 ≤ n := le_trans (by decide) hn2
    let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ σ₁ i = σ₂ i
    let k : ℕ := S.card
    ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P =
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
          ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) := by
  intro hn ν δ S k
  have hr : ∀ i : Fin n, r i ≤ n := fun i ↦ (h.2.1 i).2
  have hr1 : ∀ i : Fin n, 1 ≤ r i := fun i ↦ (h.2.1 i).1
  have hm_pair : Measurable
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ₁ * permTerm M σ₂) :=
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).mul
      (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
  have hindXZ : (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) ⟂ᵢ[P]
      (fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂) :=
    h.2.2.2.1.comp hm_pair hm_pair
  have hX_meas : AEStronglyMeasurable (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) P :=
    (integrable_X_permTerm_mul h σ₁ σ₂).aestronglyMeasurable
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂) P :=
    (Z_pair_indep_and_integrable h σ₁ σ₂).1.aestronglyMeasurable
  have hsplit : ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P =
      (∫ ω, permTerm (X ω) σ₁ * permTerm (X ω) σ₂ ∂P) *
        (∫ ω, permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂ ∂P) := by
    have heq : (fun ω ↦ permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂) =
        fun ω ↦ (permTerm (X ω) σ₁ * permTerm (X ω) σ₂) *
          (permTerm (Z ω) σ₁ * permTerm (Z ω) σ₂) := by
      ext ω
      simp only [permTerm_hadamard]
      ring
    rw [heq]
    exact hindXZ.integral_fun_mul_eq_mul_integral hX_meas hZ_meas
  have hX_rows := iIndepFun_rows_constrainedBinaryMatrices hr h.2.2.1
  have hX_row_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ X ω i (σ₁ i) * X ω i (σ₂ i)) P :=
    hX_rows.comp (fun i v ↦ v (σ₁ i) * v (σ₂ i))
      fun i ↦ (measurable_pi_apply (σ₁ i)).mul (measurable_pi_apply (σ₂ i))
  have hX_row_meas :
      ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ X ω i (σ₁ i) * X ω i (σ₂ i)) P := fun i ↦
    (((Matrix.measurable_apply (i := i) (j := σ₁ i)).mul
      (Matrix.measurable_apply (i := i) (j := σ₂ i))).aemeasurable.comp_aemeasurable
        h.2.2.1.aemeasurable).aestronglyMeasurable
  have hEX : ∫ ω, permTerm (X ω) σ₁ * permTerm (X ω) σ₂ ∂P =
      ∏ i : Fin n,
        if σ₁ i = σ₂ i then (r i : ℝ) / (n : ℝ)
        else (r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have heqX : (fun ω ↦ permTerm (X ω) σ₁ * permTerm (X ω) σ₂) =
        fun ω ↦ ∏ i : Fin n, X ω i (σ₁ i) * X ω i (σ₂ i) := by
      ext ω
      simp only [permTerm_def, Finset.prod_mul_distrib]
    rw [heqX, hX_row_indep.integral_fun_prod_eq_prod_integral hX_row_meas]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hσ : σ₁ i = σ₂ i
    · simp only [hσ, ↓reduceIte]
      have hsq : (fun ω ↦ X ω i (σ₂ i) * X ω i (σ₂ i)) = fun ω ↦ (X ω i (σ₂ i)) ^ 2 := by
        ext ω; rw [sq]
      rw [hsq]
      exact integral_entry_sq_constrainedBinaryMatrices hn hr h.2.2.1 i (σ₂ i)
    · simp only [hσ, ↓reduceIte]
      exact integral_entry_mul_entry_constrainedBinaryMatrices hn2 hr h.2.2.1 i hσ
  have hEZ := (Z_pair_indep_and_integrable h σ₁ σ₂).2
  rw [hsplit, hEX, hEZ, ← Finset.prod_mul_distrib]
  have hprod_split :
      (∏ i : Fin n,
        (if σ₁ i = σ₂ i then (r i : ℝ) / (n : ℝ)
          else (r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (if σ₁ i = σ₂ i then δ else ν ^ 2)) =
      (∏ j ∈ S, δ * ((r j : ℝ) / (n : ℝ))) *
        ∏ i ∈ Sᶜ, ν ^ 2 * ((r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hfilt := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ₁ i = σ₂ i)
      (fun i ↦
        (if σ₁ i = σ₂ i then (r i : ℝ) / (n : ℝ)
          else (r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (if σ₁ i = σ₂ i then δ else ν ^ 2))).symm
    rw [hfilt]
    have hSc : Finset.univ.filter (fun i : Fin n ↦ ¬ σ₁ i = σ₂ i) = Sᶜ := by
      ext i; simp [S]
    rw [show Finset.univ.filter (fun i : Fin n ↦ σ₁ i = σ₂ i) = S from rfl, hSc]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ ?_)
    · have hjσ : σ₁ j = σ₂ j := (Finset.mem_filter.mp hj).2
      simp [hjσ, mul_comm]
    · have hiσ : ¬ σ₁ i = σ₂ i := by simpa [S] using hi
      simp [hiσ, mul_comm]
  rw [hprod_split]
  have hk_le : k ≤ n := by
    simpa [k] using (Finset.card_le_univ S)
  have hcard_Sc : Sᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hS_prod_split : ∏ j ∈ S, δ * ((r j : ℝ) / (n : ℝ)) =
      δ ^ k * (∏ j ∈ S, (r j : ℝ)) / (n : ℝ) ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const]
    change δ ^ k * ((∏ j ∈ S, (r j : ℝ)) / (n : ℝ) ^ k) = _
    ring
  have hSc_prod_split :
      ∏ i ∈ Sᶜ, ν ^ 2 * ((r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (ν ^ 2) ^ (n - k) * (∏ i ∈ Sᶜ, (r i : ℝ)) ^ 2 * (∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ))) /
        ((n : ℝ) ^ (n - k) * ((n : ℝ) - 1) ^ (n - k)) := by
    have hterm : ∀ i ∈ Sᶜ,
        ν ^ 2 * ((r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) =
          (ν ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((r i : ℝ) ^ 2 * (1 - 1 / (r i : ℝ))) := by
      intro i _
      have hri_ne : (r i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr1 i; omega)
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard_Sc,
      Finset.prod_mul_distrib, Finset.prod_pow, div_pow, mul_pow]
    ring
  have hprod_r : ∏ i : Fin n, (r i : ℝ) = (∏ j ∈ S, (r j : ℝ)) * ∏ i ∈ Sᶜ, (r i : ℝ) := by
    have hSc : Finset.univ.filter (fun i : Fin n ↦ ¬ σ₁ i = σ₂ i) = Sᶜ := by
      ext i; simp [S]
    have hfilt := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ σ₁ i = σ₂ i) (fun i ↦ (r i : ℝ))).symm
    change ∏ i : Fin n, (r i : ℝ) =
      (∏ j ∈ S, (r j : ℝ)) * ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ σ₁ i = σ₂ i), (r i : ℝ)
      at hfilt
    rw [hSc] at hfilt
    exact hfilt
  have hmean_div : constrainedMean r ν / (n.factorial : ℝ) =
      (∏ j ∈ S, (r j : ℝ)) * (∏ i ∈ Sᶜ, (r i : ℝ)) * ν ^ n / (n : ℝ) ^ n := by
    rw [constrainedMean_def, hprod_r]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hS_ne : (∏ j ∈ S, (r j : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hr1 j)).ne'
  have hν_ne : ν ≠ 0 := h.integral_Z_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hpow_n_eq : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hpow_ν_eq : ν ^ (2 * n) = (ν ^ 2) ^ k * (ν ^ 2) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le, pow_mul]
  rw [hS_prod_split, hSc_prod_split, hmean_div]
  have hstep :
      (δ ^ k * (∏ j ∈ S, (r j : ℝ)) / (n : ℝ) ^ k) *
        ((ν ^ 2) ^ (n - k) * (∏ i ∈ Sᶜ, (r i : ℝ)) ^ 2 * (∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ))) /
          ((n : ℝ) ^ (n - k) * ((n : ℝ) - 1) ^ (n - k))) =
      (((∏ j ∈ S, (r j : ℝ)) * (∏ i ∈ Sᶜ, (r i : ℝ)) * ν ^ n / (n : ℝ) ^ n) ^ 2 *
        (δ / ν ^ 2) ^ k * ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) *
        (1 / ∏ j ∈ S, (r j : ℝ)) * ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ))) := by
    have hν2_pow : (ν ^ n) ^ 2 = (ν ^ 2) ^ k * (ν ^ 2) ^ (n - k) := by
      rw [← pow_mul, mul_comm n 2, hpow_ν_eq]
    have hn_pow_sq : ((n : ℝ) ^ n) ^ 2 = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) * (n : ℝ) ^ n := by
      rw [sq, hpow_n_eq]
    rw [div_pow, div_pow, mul_pow, mul_pow, hν2_pow, hn_pow_sq]
    field_simp [hS_ne, hν_ne, hn_ne, hn1_ne]
  exact hstep

/-- **Upper pairwise cross-moment bound**:
for `2 ≤ n` and `2 ≤ rowCountMin hn r`,
$\mathbb{E}[R_{\sigma_1} R_{\sigma_2}] \le
(\mu_n / n!)^2 \cdot \alpha_{\mathrm{up}} \cdot \beta_{\mathrm{up}}^k$. -/
theorem integral_permTerm_mul_permTerm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn2 : 2 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P (by omega) r X Z)
    (hr2 : 2 ≤ rowCountMin (by omega) r)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let ν := ∫ ω, Z ω ⟨0, by omega⟩ ⟨0, by omega⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ∂P
    ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P ≤
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 *
        alphaUp n (rowCountMax (by omega) r) *
        (betaUp n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^
          (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card := by
  intro ν δ
  let hn : 1 ≤ n := by omega
  let rLow := rowCountMin hn r
  let rUp := rowCountMax hn r
  let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i
  have heq := integral_permTerm_mul_permTerm_eq hn2 h σ₁ σ₂
  dsimp only at heq
  change ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P =
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
          ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) at heq
  rw [heq]
  have hk_le : k ≤ n := by simpa [k, S] using Finset.card_le_univ S
  have hcard_Sc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin]
  have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrUp_ge2 : 2 ≤ rUp := le_trans hr2 (rowCountMin_le_rowCountMax hn r)
  have hrUp_pos : (0 : ℝ) < (rUp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrUp1_pos : (0 : ℝ) < (rUp : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast hrUp_ge2
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hν_pos : 0 < ν := h.integral_Z_pos
  have hδ_pos : 0 < δ := h.integral_Z_sq_pos
  have hprod_S : (rLow : ℝ) ^ k ≤ ∏ j ∈ S, (r j : ℝ) := by
    calc (rLow : ℝ) ^ k = ∏ _j ∈ S, (rLow : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ S, (r j : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            fun j _ ↦ by exact_mod_cast rowCountMin_le hn r j
  have hinv_S : 1 / ∏ j ∈ S, (r j : ℝ) ≤ 1 / (rLow : ℝ) ^ k :=
    one_div_le_one_div_of_le (by positivity) hprod_S
  have hprod_Sc : ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) ≤ (((rUp : ℝ) - 1) / (rUp : ℝ)) ^ (n - k) := by
    calc ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ))
        ≤ ∏ _i ∈ Sᶜ, (((rUp : ℝ) - 1) / (rUp : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
          · have h1 : (1 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (h.2.1 i).1
            have hdiv : 1 / (r i : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
            linarith
          · have hri_pos : (0 : ℝ) < (r i : ℝ) := Nat.cast_pos.mpr (h.2.1 i).1
            have hle : (r i : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast le_rowCountMax hn r i
            have hdiv : 1 / (rUp : ℝ) ≤ 1 / (r i : ℝ) := one_div_le_one_div_of_le hri_pos hle
            have hid : (((rUp : ℝ) - 1) / (rUp : ℝ)) = 1 - 1 / (rUp : ℝ) := by field_simp
            linarith
      _ = (((rUp : ℝ) - 1) / (rUp : ℝ)) ^ (n - k) := by rw [Finset.prod_const, hcard_Sc]
  have hfac1 : (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
      ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
      ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) ≤
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / (rLow : ℝ) ^ k) *
          (((rUp : ℝ) - 1) / (rUp : ℝ)) ^ (n - k) := by
    have hnn1 : 0 ≤ ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ by
        have : (1 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (h.2.1 i).1
        have : 1 / (r i : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
    have h_pre : 0 ≤ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) := by positivity
    calc (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
            ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
            ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ))
        ≤ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
            ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / (rLow : ℝ) ^ k) *
            ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) := by gcongr
      _ ≤ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
            ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / (rLow : ℝ) ^ k) *
            (((rUp : ℝ) - 1) / (rUp : ℝ)) ^ (n - k) := by gcongr
  refine hfac1.trans_eq ?_
  change _ = (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * alphaUp n rUp *
    (betaUp n rLow rUp ν δ) ^ k
  rw [alphaUp_def, betaUp_def]
  have hn1_pow : ((n : ℝ) - 1) ^ n = ((n : ℝ) - 1) ^ k * ((n : ℝ) - 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hrUp_pow : (rUp : ℝ) ^ n = (rUp : ℝ) ^ k * (rUp : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hrUp1_pow : ((rUp : ℝ) - 1) ^ n = ((rUp : ℝ) - 1) ^ k * ((rUp : ℝ) - 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  simp only [div_pow, mul_pow]
  rw [hn1_pow, hrUp_pow, hrUp1_pow]
  field_simp [hrLow_pos.ne', hrUp_pos.ne', hrUp1_pos.ne', hn_pos.ne', hn1_pos.ne', hν_pos.ne']

/-- **Lower pairwise cross-moment bound (Section 2, line 516)**:
for `2 ≤ n` and `2 ≤ rowCountMin hn r`,
$(\mu_n / n!)^2 \cdot \alpha_{\mathrm{low}} \cdot \beta_{\mathrm{low}}^k \le
\mathbb{E}[R_{\sigma_1} R_{\sigma_2}]$. -/
theorem le_integral_permTerm_mul_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn2 : 2 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P (by omega) r X Z)
    (hr2 : 2 ≤ rowCountMin (by omega) r)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let ν := ∫ ω, Z ω ⟨0, by omega⟩ ⟨0, by omega⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ∂P
    (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 *
        alphaLow n (rowCountMin (by omega) r) *
        (betaLow n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^
          (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card ≤
      ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P := by
  intro ν δ
  let hn : 1 ≤ n := by omega
  let rLow := rowCountMin hn r
  let rUp := rowCountMax hn r
  let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i
  have heq := integral_permTerm_mul_permTerm_eq hn2 h σ₁ σ₂
  dsimp only at heq
  change ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P =
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
          ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) at heq
  rw [heq]
  have hk_le : k ≤ n := by simpa [k, S] using Finset.card_le_univ S
  have hcard_Sc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin]
  have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrLow1_pos : (0 : ℝ) < (rLow : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hr2
    linarith
  have hrUp_ge2 : 2 ≤ rUp := le_trans hr2 (rowCountMin_le_rowCountMax hn r)
  have hrUp_pos : (0 : ℝ) < (rUp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hν_pos : 0 < ν := h.integral_Z_pos
  have hδ_pos : 0 < δ := h.integral_Z_sq_pos
  have hprod_S : ∏ j ∈ S, (r j : ℝ) ≤ (rUp : ℝ) ^ k := by
    calc ∏ j ∈ S, (r j : ℝ)
        ≤ ∏ _j ∈ S, (rUp : ℝ) := Finset.prod_le_prod₀
            (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ by exact_mod_cast le_rowCountMax hn r j
      _ = (rUp : ℝ) ^ k := by rw [Finset.prod_const]
  have hinv_S : 1 / (rUp : ℝ) ^ k ≤ 1 / ∏ j ∈ S, (r j : ℝ) :=
    one_div_le_one_div_of_le (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (h.2.1 j).1) hprod_S
  have hprod_Sc : (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k) ≤ ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) := by
    calc (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k)
        = ∏ _i ∈ Sᶜ, (((rLow : ℝ) - 1) / (rLow : ℝ)) := by rw [Finset.prod_const, hcard_Sc]
      _ ≤ ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          have hle : (rLow : ℝ) ≤ (r i : ℝ) := by exact_mod_cast rowCountMin_le hn r i
          have hdiv : 1 / (r i : ℝ) ≤ 1 / (rLow : ℝ) := one_div_le_one_div_of_le hrLow_pos hle
          have hid : (((rLow : ℝ) - 1) / (rLow : ℝ)) = 1 - 1 / (rLow : ℝ) := by field_simp
          linarith
  have hfac_eq : (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 *
      alphaLow n rLow * (betaLow n rLow rUp ν δ) ^ k =
      (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
        ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / (rUp : ℝ) ^ k) *
          (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k) := by
    rw [alphaLow_def, betaLow_def]
    have hn1_pow : ((n : ℝ) - 1) ^ n = ((n : ℝ) - 1) ^ k * ((n : ℝ) - 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hrLow_pow : (rLow : ℝ) ^ n = (rLow : ℝ) ^ k * (rLow : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hrLow1_pow : ((rLow : ℝ) - 1) ^ n =
        ((rLow : ℝ) - 1) ^ k * ((rLow : ℝ) - 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    simp only [div_pow, mul_pow]
    rw [hn1_pow, hrLow_pow, hrLow1_pow]
    field_simp [hrLow_pos.ne', hrLow1_pos.ne', hrUp_pos.ne', hn_pos.ne', hn1_pos.ne', hν_pos.ne']
  rw [hfac_eq]
  have hnn1 : 0 ≤ (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k) := by positivity
  calc (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
          ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / (rUp : ℝ) ^ k) *
          (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k)
      ≤ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
          ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
          (((rLow : ℝ) - 1) / (rLow : ℝ)) ^ (n - k) := by gcongr
    _ ≤ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * (δ / ν ^ 2) ^ k *
          ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - k)) * (1 / ∏ j ∈ S, (r j : ℝ)) *
          ∏ i ∈ Sᶜ, (1 - 1 / (r i : ℝ)) := by gcongr

private lemma sum_perm_pair_apply_agree_card_eq (n : ℕ) (f : ℕ → ℝ) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      f (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card) =
      (n.factorial : ℝ) ^ 2 *
        ∑ k ∈ Finset.range (n + 1), f k / (k.factorial : ℝ) * altInvFactorialSum (n - k) := by
  have hinner : ∀ σ₁ : Equiv.Perm (Fin n),
      (∑ σ₂ : Equiv.Perm (Fin n),
        f (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (numDerangements (n - k) : ℝ)) * f k := by
    intro σ₁
    have hbij : (∑ σ₂ : Equiv.Perm (Fin n),
        f (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card) =
        ∑ τ : Equiv.Perm (Fin n), f τ.fixedPointCount := by
      calc (∑ σ₂ : Equiv.Perm (Fin n),
            f (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card)
          = ∑ σ₂ : Equiv.Perm (Fin n), f (σ₁⁻¹ * σ₂).fixedPointCount := by
            refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
            congr 1
            rw [Equiv.Perm.fixedPointCount_eq_card_filter]
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
            constructor
            · intro h
              rw [← h]
              exact σ₁.symm_apply_apply i
            · intro h
              have h1 := congrArg σ₁ h
              rw [σ₁.apply_symm_apply] at h1
              exact h1.symm
        _ = ∑ τ : Equiv.Perm (Fin n), f τ.fixedPointCount :=
            Equiv.sum_comp (Equiv.mulLeft σ₁⁻¹) (fun τ ↦ f τ.fixedPointCount)
    rw [hbij]
    have hmaps : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        τ.fixedPointCount ∈ Finset.range (n + 1) := by
      intro τ _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa using Equiv.Perm.fixedPointCount_le_card τ
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_const : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ.fixedPointCount = k),
        f τ.fixedPointCount = ((Equiv.Perm.rencontres (Fin n) k).card : ℝ) * f k := by
      have hc : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ.fixedPointCount = k),
          f τ.fixedPointCount =
          ∑ _τ ∈ Equiv.Perm.rencontres (Fin n) k, f k := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [(Finset.mem_filter.mp hτ).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const, Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements, Fintype.card_fin,
      Nat.cast_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [altInvFactorialSum_eq_numDerangements_div]
  have hchoose : (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (by rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hk_le])
  have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_nk : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hchoose_eq : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hfac_k hfac_nk)]
    linarith [hchoose]
  rw [hchoose_eq]
  ring

private lemma sum_mul_beta_altInvFactorialSum (n : ℕ) (m a β : ℝ) :
    (n.factorial : ℝ) ^ 2 *
      ∑ k ∈ Finset.range (n + 1),
        ((m / (n.factorial : ℝ)) ^ 2 * a * β ^ k) / (k.factorial : ℝ) *
          altInvFactorialSum (n - k) =
      m ^ 2 * a *
        ∑ k ∈ Finset.range (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1),
        ((m / (n.factorial : ℝ)) ^ 2 * a * β ^ k) / (k.factorial : ℝ) *
          altInvFactorialSum (n - k)) =
      ((m / (n.factorial : ℝ)) ^ 2 * a) *
        ∑ k ∈ Finset.range (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_eq, ← mul_assoc]
  congr 1
  rw [div_pow]
  field_simp [hfac_ne]

/-- **Derangement-sum second-moment upper bound**:
for `2 ≤ n` and `2 ≤ rowCountMin hn r`,
\[
  \mathbb{E}[T_n^2] \le \mu_n^2 \alpha_{\mathrm{up}}
    \sum_{k=0}^n \frac{\beta_{\mathrm{up}}^k}{k!} b_{n-k}.
\] -/
theorem integral_perm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn2 : 2 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P (by omega) r X Z)
    (hr2 : 2 ≤ rowCountMin (by omega) r) :
    let ν := ∫ ω, Z ω ⟨0, by omega⟩ ⟨0, by omega⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ∂P
    ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P ≤
      (constrainedMean r ν) ^ 2 * alphaUp n (rowCountMax (by omega) r) *
        ∑ k ∈ Finset.range (n + 1),
          (betaUp n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^ k /
            (k.factorial : ℝ) * altInvFactorialSum (n - k) := by
  intro ν δ
  rw [integral_perm_sq_eq_sum h]
  have hsum_le :
      (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P) ≤
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * alphaUp n (rowCountMax (by omega) r) *
          (betaUp n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^
            (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card := by
    refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
    exact integral_permTerm_mul_permTerm_le hn2 h hr2 σ₁ σ₂
  refine hsum_le.trans_eq ?_
  rw [sum_perm_pair_apply_agree_card_eq n
    (fun k ↦ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * alphaUp n (rowCountMax (by omega) r) *
      (betaUp n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^ k),
    sum_mul_beta_altInvFactorialSum]

/-- **Derangement-sum second-moment lower bound**:
for `2 ≤ n` and `2 ≤ rowCountMin hn r`,
\[
  \mu_n^2 \alpha_{\mathrm{low}}
    \sum_{k=0}^n \frac{\beta_{\mathrm{low}}^k}{k!} b_{n-k} \le \mathbb{E}[T_n^2].
\] -/
theorem le_integral_perm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn2 : 2 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P (by omega) r X Z)
    (hr2 : 2 ≤ rowCountMin (by omega) r) :
    let ν := ∫ ω, Z ω ⟨0, by omega⟩ ⟨0, by omega⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ∂P
    (constrainedMean r ν) ^ 2 * alphaLow n (rowCountMin (by omega) r) *
        ∑ k ∈ Finset.range (n + 1),
          (betaLow n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^ k /
            (k.factorial : ℝ) * altInvFactorialSum (n - k) ≤
      ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P := by
  intro ν δ
  rw [integral_perm_sq_eq_sum h]
  have hsum_le :
      (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * alphaLow n (rowCountMin (by omega) r) *
          (betaLow n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^
            (Finset.univ.filter fun i : Fin n ↦ σ₁ i = σ₂ i).card) ≤
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∫ ω, permTerm (X ω ⊙ Z ω) σ₁ * permTerm (X ω ⊙ Z ω) σ₂ ∂P := by
    refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
    exact le_integral_permTerm_mul_permTerm hn2 h hr2 σ₁ σ₂
  refine le_trans ?_ hsum_le
  rw [← sum_mul_beta_altInvFactorialSum n (constrainedMean r ν)
    (alphaLow n (rowCountMin (by omega) r))
    (betaLow n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ),
    sum_perm_pair_apply_agree_card_eq n
    (fun k ↦ (constrainedMean r ν / (n.factorial : ℝ)) ^ 2 * alphaLow n (rowCountMin (by omega) r) *
      (betaLow n (rowCountMin (by omega) r) (rowCountMax (by omega) r) ν δ) ^ k)]

end IsConstrainedRandomMatrix

end SecondMomentIdentities

end Papers.arxiv_2112_05627
