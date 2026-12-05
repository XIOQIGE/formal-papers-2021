module
/- Source paper attribution (adapted work): "A simplified proof of the Johansson-Molloy
   Theorem using the Rosenfeld counting method" by Anders Martinsson (2021),
   https://arxiv.org/abs/2111.06214.
   Copyright (c) 2021 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_06214.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# Independent List Avoidance, Negative Correlation, and AM-GM Lower Bounds

This module formalizes the probabilistic "coupon collector" reduction of `main.tex:160-170`:
given lists `L i` (`i ∈ I`, `#I ≤ Δ`) and independent uniform draws `X_i ∈ L_i`, we analyze the
random set `𝐗 = K \ {X_i | i ∈ I}` of unblocked colors in a target palette `K` of size `k`.

## Main declarations

* `Papers.arxiv_2111_06214.productSampleSpace`: uniform product space `∏_{i ∈ I} L_i`.
* `Papers.arxiv_2111_06214.unblockedColors`: the unblocked palette `𝐗 = K \ {X_i | i ∈ I}`
  (`main.tex:160`).
* `Papers.arxiv_2111_06214.unblocked_events_negatively_correlated`: negative correlation
  `ℙ(j₁ ∈ 𝐗 ∧ j₂ ∈ 𝐗) ≤ ℙ(j₁ ∈ 𝐗) * ℙ(j₂ ∈ 𝐗)` for `j₁ ≠ j₂` (`main.tex:162`).
* `Papers.arxiv_2111_06214.var_card_unblockedColors_le_expect`: variance bound
  `Var(|𝐗|) ≤ 𝔼[|𝐗|]` and Chebyshev concentration (`main.tex:162`).
* `Papers.arxiv_2111_06214.condExpect_card_unblockedColors_eq`: exact conditional expectation
  given the small-list choices (`main.tex:165`).
* `Papers.arxiv_2111_06214.expect_card_unblockedColors_ge`: the AM-GM and product-reordering
  exponential lower bound `(k - b) * exp(-(t / (t - 1)) * Δ / (k - b))` (`main.tex:166-170`).
-/

public section

namespace Papers.arxiv_2111_06214

open Finset
open scoped BigOperators

/-! ### Product sample space and unblocked colors `𝐗` (`main.tex:160`) -/

/-- The finite product sample space `∏_{i ∈ I} L i` of independent uniform choices `X_i ∈ L_i`. -/
noncomputable def productSampleSpace {ι α : Type*} (I : Finset ι) (L : ι → Finset α) :
    Finset (↥I → α) := by
  classical
  exact Fintype.piFinset (fun i : ↥I ↦ L i.1)

theorem mem_productSampleSpace {ι α : Type*} (I : Finset ι) (L : ι → Finset α)
    (x : ↥I → α) :
    x ∈ productSampleSpace I L ↔ ∀ i : ↥I, x i ∈ L i.1 := by
  classical
  simp only [productSampleSpace, Fintype.mem_piFinset]

theorem card_productSampleSpace {ι α : Type*} (I : Finset ι) (L : ι → Finset α) :
    #(productSampleSpace I L) = ∏ i ∈ I, #(L i) := by
  classical
  unfold productSampleSpace
  rw [Fintype.card_piFinset]
  exact Finset.prod_coe_sort I (fun i ↦ #(L i))

theorem productSampleSpace_nonempty {ι α : Type*} {I : Finset ι} {L : ι → Finset α}
    (hL : ∀ i ∈ I, (L i).Nonempty) :
    (productSampleSpace I L).Nonempty := by
  refine ⟨fun i ↦ Classical.choose (hL i.1 i.2), ?_⟩
  rw [mem_productSampleSpace]
  intro i
  exact Classical.choose_spec (hL i.1 i.2)

/-- The set `𝐗 = K \ {x_i | i ∈ I}` of colors in `K` avoided by all draws `(x_i)_{i ∈ I}`
(`main.tex:160`). -/
noncomputable def unblockedColors {ι α : Type*} (K : Finset α) (I : Finset ι)
    (x : ↥I → α) : Finset α := by
  classical
  exact K.filter (fun j ↦ ∀ i : ↥I, x i ≠ j)

theorem mem_unblockedColors {ι α : Type*} (K : Finset α) (I : Finset ι)
    (x : ↥I → α) (j : α) :
    j ∈ unblockedColors K I x ↔ j ∈ K ∧ ∀ i : ↥I, x i ≠ j := by
  classical
  simp only [unblockedColors, Finset.mem_filter]

theorem unblockedColors_eq_sdiff_image {ι α : Type*} [DecidableEq α]
    (K : Finset α) (I : Finset ι) (x : ↥I → α) :
    unblockedColors K I x = K \ Finset.univ.image x := by
  ext j
  simp only [mem_unblockedColors, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists]

/-! ### Exact avoidance probabilities and expectation (`main.tex:162, 165`) -/

/-- Exact probability that a single color `j` is avoided by all independent uniform draws. -/
theorem prob_color_avoided {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (L : ι → Finset α) (j : α) :
    uniformProb (productSampleSpace I L) (fun x ↦ ∀ i : ↥I, x i ≠ j) =
      ∏ i ∈ I, ((#((L i).erase j) : ℝ) / (#(L i) : ℝ)) := by
  classical
  rw [uniformProb_eq_card_filter_div]
  have hfilter :
      (productSampleSpace I L).filter (fun x ↦ ∀ i : ↥I, x i ≠ j) =
        productSampleSpace I (fun i ↦ (L i).erase j) := by
    ext x
    simp only [Finset.mem_filter, mem_productSampleSpace, Finset.mem_erase, ne_eq]
    constructor
    · intro hx i
      exact ⟨hx.2 i, hx.1 i⟩
    · intro hx
      exact ⟨fun i ↦ (hx i).2, fun i ↦ (hx i).1⟩
  rw [hfilter, card_productSampleSpace, card_productSampleSpace]
  push_cast
  rw [← Finset.prod_div_distrib]

/-- Avoidance probability rewritten as `∏_{i ∈ I : j ∈ L_i} (1 - 1 / |L_i|)` (`main.tex:165`). -/
theorem prob_color_avoided_eq_prod_filter {ι α : Type*} [DecidableEq α]
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty) (j : α) :
    uniformProb (productSampleSpace I L) (fun x ↦ ∀ i : ↥I, x i ≠ j) =
      ∏ i ∈ I.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ)) := by
  rw [prob_color_avoided, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  have hpos : (0 : ℝ) < (#(L i) : ℝ) := Nat.cast_pos.mpr (hL i hi).card_pos
  by_cases hj : j ∈ L i
  · simp only [hj, ↓reduceIte]
    have hcard : #((L i).erase j) + 1 = #(L i) := Finset.card_erase_add_one hj
    have hcast : (#((L i).erase j) : ℝ) = (#(L i) : ℝ) - 1 := by
      have hc : (#((L i).erase j) : ℝ) + 1 = (#(L i) : ℝ) := by exact_mod_cast hcard
      linarith
    rw [hcast, sub_div, div_self hpos.ne']
  · simp only [hj, ↓reduceIte, Finset.erase_eq_of_notMem hj, div_self hpos.ne']

/-- Exact expected number of unblocked colors `𝔼[|𝐗|]` (`main.tex:165`). -/
theorem expect_card_unblockedColors {ι α : Type*} [DecidableEq α]
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty) (K : Finset α) :
    uniformExpect (productSampleSpace I L) (fun x ↦ (#(unblockedColors K I x) : ℝ)) =
      ∑ j ∈ K, ∏ i ∈ I.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ)) := by
  classical
  have hcard : ∀ x : ↥I → α,
      (#(unblockedColors K I x) : ℝ) =
        ∑ j ∈ K, (if ∀ i : ↥I, x i ≠ j then (1 : ℝ) else 0) := by
    intro x
    have hflt : unblockedColors K I x = K.filter (fun j ↦ ∀ i : ↥I, x i ≠ j) := by
      ext j
      simp [mem_unblockedColors]
    rw [hflt, Finset.sum_boole]
  simp_rw [hcard]
  rw [uniformExpect_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← uniformProb_eq_uniformExpect_indicator, prob_color_avoided_eq_prod_filter hL j]

/-! ### Negative correlation, variance bound, and Chebyshev concentration (`main.tex:162`) -/

/-- Exact probability that two colors `j₁, j₂` are simultaneously avoided. -/
theorem prob_two_colors_avoided {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (L : ι → Finset α) (j₁ j₂ : α) :
    uniformProb (productSampleSpace I L)
        (fun x ↦ (∀ i : ↥I, x i ≠ j₁) ∧ ∀ i : ↥I, x i ≠ j₂) =
      ∏ i ∈ I, ((#(((L i).erase j₁).erase j₂) : ℝ) / (#(L i) : ℝ)) := by
  classical
  rw [uniformProb_eq_card_filter_div]
  have hfilter :
      (productSampleSpace I L).filter
          (fun x ↦ (∀ i : ↥I, x i ≠ j₁) ∧ ∀ i : ↥I, x i ≠ j₂) =
        productSampleSpace I (fun i ↦ ((L i).erase j₁).erase j₂) := by
    ext x
    simp only [Finset.mem_filter, mem_productSampleSpace, Finset.mem_erase, ne_eq]
    constructor
    · intro hx i
      exact ⟨hx.2.2 i, hx.2.1 i, hx.1 i⟩
    · intro hx
      exact ⟨fun i ↦ (hx i).2.2, fun i ↦ (hx i).2.1, fun i ↦ (hx i).1⟩
  rw [hfilter, card_productSampleSpace, card_productSampleSpace]
  push_cast
  rw [← Finset.prod_div_distrib]

private lemma erase_two_div_le_mul {α : Type*} [DecidableEq α] (S : Finset α)
    {j₁ j₂ : α} (hne : j₁ ≠ j₂) :
    (#((S.erase j₁).erase j₂) : ℝ) / (#S : ℝ) ≤
      ((#(S.erase j₁) : ℝ) / (#S : ℝ)) * ((#(S.erase j₂) : ℝ) / (#S : ℝ)) := by
  by_cases hS : #S = 0
  · simp [hS]
  · have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    by_cases hj₁ : j₁ ∈ S
    · by_cases hj₂ : j₂ ∈ S
      · have hj₂' : j₂ ∈ S.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩
        have hc1 : #(S.erase j₁) + 1 = #S := Finset.card_erase_add_one hj₁
        have hc2 : #(S.erase j₂) + 1 = #S := Finset.card_erase_add_one hj₂
        have hc12 : #((S.erase j₁).erase j₂) + 1 = #(S.erase j₁) :=
          Finset.card_erase_add_one hj₂'
        have hr1 : (#(S.erase j₁) : ℝ) = (#S : ℝ) - 1 := by
          have h : (#(S.erase j₁) : ℝ) + 1 = (#S : ℝ) := by exact_mod_cast hc1
          linarith
        have hr2 : (#(S.erase j₂) : ℝ) = (#S : ℝ) - 1 := by
          have h : (#(S.erase j₂) : ℝ) + 1 = (#S : ℝ) := by exact_mod_cast hc2
          linarith
        have hr12 : (#((S.erase j₁).erase j₂) : ℝ) = (#S : ℝ) - 2 := by
          have h : (#((S.erase j₁).erase j₂) : ℝ) + 1 = (#(S.erase j₁) : ℝ) := by
            exact_mod_cast hc12
          linarith
        rw [hr1, hr2, hr12, div_mul_div_comm, div_le_div_iff₀ hpos (mul_pos hpos hpos)]
        nlinarith
      · have hj₂' : j₂ ∉ S.erase j₁ := fun h ↦ hj₂ (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hj₂, Finset.erase_eq_of_notMem hj₂', div_self hpos.ne',
          mul_one]
    · rw [Finset.erase_eq_of_notMem hj₁, div_self hpos.ne', one_mul]

/-- The events `j₁ ∈ 𝐗` and `j₂ ∈ 𝐗` (`j₁ ≠ j₂`) are negatively correlated (`main.tex:162`). -/
theorem unblocked_events_negatively_correlated {ι α : Type*}
    (K : Finset α) (I : Finset ι) (L : ι → Finset α)
    {j₁ j₂ : α} (hne : j₁ ≠ j₂) :
    uniformProb (productSampleSpace I L)
        (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) ≤
      uniformProb (productSampleSpace I L) (fun x ↦ j₁ ∈ unblockedColors K I x) *
        uniformProb (productSampleSpace I L) (fun x ↦ j₂ ∈ unblockedColors K I x) := by
  classical
  by_cases hj₁ : j₁ ∈ K
  · by_cases hj₂ : j₂ ∈ K
    · have hev1 :
          uniformProb (productSampleSpace I L) (fun x ↦ j₁ ∈ unblockedColors K I x) =
            uniformProb (productSampleSpace I L) (fun x ↦ ∀ i : ↥I, x i ≠ j₁) := by
        rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
        congr 3
        ext x
        simp only [Finset.mem_filter, mem_unblockedColors, hj₁, true_and]
      have hev2 :
          uniformProb (productSampleSpace I L) (fun x ↦ j₂ ∈ unblockedColors K I x) =
            uniformProb (productSampleSpace I L) (fun x ↦ ∀ i : ↥I, x i ≠ j₂) := by
        rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
        congr 3
        ext x
        simp only [Finset.mem_filter, mem_unblockedColors, hj₂, true_and]
      have hev12 :
          uniformProb (productSampleSpace I L)
              (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) =
            uniformProb (productSampleSpace I L)
              (fun x ↦ (∀ i : ↥I, x i ≠ j₁) ∧ ∀ i : ↥I, x i ≠ j₂) := by
        rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
        congr 3
        ext x
        simp only [Finset.mem_filter, mem_unblockedColors, hj₁, hj₂, true_and]
      rw [hev1, hev2, hev12, prob_color_avoided, prob_color_avoided, prob_two_colors_avoided,
        ← Finset.prod_mul_distrib]
      gcongr with i _
      exact erase_two_div_le_mul (L i) hne
    · have hzero :
          uniformProb (productSampleSpace I L)
            (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) = 0 := by
        rw [uniformProb_eq_card_filter_div]
        have hempty : (productSampleSpace I L).filter
            (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) = ∅ := by
          ext x
          simp only [Finset.mem_filter, mem_unblockedColors, hj₂, false_and, and_false,
            Finset.notMem_empty]
        rw [hempty]
        simp
      rw [hzero]
      exact mul_nonneg (uniformProb_nonneg _ _) (uniformProb_nonneg _ _)
  · have hzero :
        uniformProb (productSampleSpace I L)
          (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) = 0 := by
      rw [uniformProb_eq_card_filter_div]
      have hempty : (productSampleSpace I L).filter
          (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) = ∅ := by
        ext x
        simp only [Finset.mem_filter, mem_unblockedColors, hj₁, false_and, and_false,
          Finset.notMem_empty]
      rw [hempty]
      simp
    rw [hzero]
    exact mul_nonneg (uniformProb_nonneg _ _) (uniformProb_nonneg _ _)

/-- Variance upper bound `Var(|𝐗|) ≤ 𝔼[|𝐗|]` derived from negative correlation (`main.tex:162`). -/
theorem var_card_unblockedColors_le_expect {ι α : Type*}
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty) (K : Finset α) :
    uniformVar (productSampleSpace I L) (fun x ↦ (#(unblockedColors K I x) : ℝ)) ≤
      uniformExpect (productSampleSpace I L) (fun x ↦ (#(unblockedColors K I x) : ℝ)) := by
  classical
  set Ω := productSampleSpace I L
  have hΩ : Ω.Nonempty := productSampleSpace_nonempty hL
  rw [uniformVar_eq_expect_sq_sub_sq_expect hΩ]
  let ind : α → (↥I → α) → ℝ :=
    fun j x ↦ if j ∈ unblockedColors K I x then 1 else 0
  have hsum_ind : ∀ x : ↥I → α, (#(unblockedColors K I x) : ℝ) = ∑ j ∈ K, ind j x := by
    intro x
    have heq : unblockedColors K I x = K.filter (fun j ↦ j ∈ unblockedColors K I x) := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj ↦ ⟨(mem_unblockedColors K I x j).mp hj |>.1, hj⟩, fun h ↦ h.2⟩
    conv_lhs => rw [heq]
    simp only [ind, Finset.sum_boole]
  have hE : uniformExpect Ω (fun x ↦ (#(unblockedColors K I x) : ℝ)) =
      ∑ j ∈ K, uniformProb Ω (fun x ↦ j ∈ unblockedColors K I x) := by
    simp_rw [hsum_ind]
    rw [uniformExpect_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [uniformProb_eq_uniformExpect_indicator]
  have hsq : ∀ x : ↥I → α,
      (#(unblockedColors K I x) : ℝ) ^ 2 =
        ∑ j₁ ∈ K, ∑ j₂ ∈ K, ind j₁ x * ind j₂ x := by
    intro x
    rw [hsum_ind x, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Finset.mul_sum]
  have hE2 :
      uniformExpect Ω (fun x ↦ (#(unblockedColors K I x) : ℝ) ^ 2) =
        ∑ j₁ ∈ K, ∑ j₂ ∈ K,
          uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x) := by
    simp_rw [hsq, uniformExpect_sum]
    apply Finset.sum_congr rfl
    intro j₁ _
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [uniformProb_eq_uniformExpect_indicator]
    congr 1
    ext x
    dsimp only [ind]
    by_cases h1 : j₁ ∈ unblockedColors K I x
    · by_cases h2 : j₂ ∈ unblockedColors K I x
      · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
      · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
  have hpair : ∀ j₁ ∈ K,
      (∑ j₂ ∈ K,
        uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x)) ≤
        uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) +
          ∑ j₂ ∈ K,
            uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) *
              uniformProb Ω (fun x ↦ j₂ ∈ unblockedColors K I x) := by
    intro j₁ hj₁
    rw [← Finset.add_sum_erase K _ hj₁]
    have hdiag :
        uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₁ ∈ unblockedColors K I x) =
          uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) := by
      rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
      congr 3
      ext x
      simp
    rw [hdiag]
    have hoff :
        (∑ j₂ ∈ K.erase j₁,
          uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x)) ≤
          ∑ j₂ ∈ K.erase j₁,
            uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) *
              uniformProb Ω (fun x ↦ j₂ ∈ unblockedColors K I x) := by
      apply Finset.sum_le_sum
      intro j₂ hj₂
      exact unblocked_events_negatively_correlated K I L (Finset.ne_of_mem_erase hj₂).symm
    have hsub :
        (∑ j₂ ∈ K.erase j₁,
          uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) *
            uniformProb Ω (fun x ↦ j₂ ∈ unblockedColors K I x)) ≤
          ∑ j₂ ∈ K,
            uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) *
              uniformProb Ω (fun x ↦ j₂ ∈ unblockedColors K I x) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₁ K)
      intro j₂ _ _
      exact mul_nonneg (uniformProb_nonneg _ _) (uniformProb_nonneg _ _)
    linarith
  have hsum_pair :
      uniformExpect Ω (fun x ↦ (#(unblockedColors K I x) : ℝ) ^ 2) ≤
        uniformExpect Ω (fun x ↦ (#(unblockedColors K I x) : ℝ)) +
          (uniformExpect Ω (fun x ↦ (#(unblockedColors K I x) : ℝ))) ^ 2 := by
    rw [hE2, hE]
    calc
      (∑ j₁ ∈ K, ∑ j₂ ∈ K,
          uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x ∧ j₂ ∈ unblockedColors K I x))
          ≤ ∑ j₁ ∈ K,
              (uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) +
                ∑ j₂ ∈ K,
                  uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x) *
                    uniformProb Ω (fun x ↦ j₂ ∈ unblockedColors K I x)) :=
            Finset.sum_le_sum hpair
      _ = (∑ j₁ ∈ K, uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x)) +
            (∑ j₁ ∈ K, uniformProb Ω (fun x ↦ j₁ ∈ unblockedColors K I x)) ^ 2 := by
            rw [Finset.sum_add_distrib, sq, Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro j₁ _
            rw [Finset.mul_sum]
  linarith

/-- Quantitative Chebyshev concentration for `|𝐗|` (`main.tex:162`):
`ℙ(|𝐗| ≤ 𝔼[|𝐗|] / 2) ≤ 4 / 𝔼[|𝐗|]`. -/
theorem prob_card_unblockedColors_le_half_expect {ι α : Type*}
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty)
    (K : Finset α)
    (hμ : 0 < uniformExpect (productSampleSpace I L)
      (fun x ↦ (#(unblockedColors K I x) : ℝ))) :
    uniformProb (productSampleSpace I L)
        (fun x ↦ (#(unblockedColors K I x) : ℝ) ≤
          uniformExpect (productSampleSpace I L)
            (fun y ↦ (#(unblockedColors K I y) : ℝ)) / 2) ≤
      4 / uniformExpect (productSampleSpace I L)
        (fun x ↦ (#(unblockedColors K I x) : ℝ)) := by
  set Ω := productSampleSpace I L
  set f : (↥I → α) → ℝ := fun x ↦ (#(unblockedColors K I x) : ℝ)
  set μ := uniformExpect Ω f
  have hΩ : Ω.Nonempty := productSampleSpace_nonempty hL
  have hhalf : 0 < μ / 2 := by linarith
  have hrew : (fun x ↦ f x ≤ μ / 2) = (fun x ↦ f x ≤ μ - μ / 2) := by
    ext x
    ring_nf
  rw [hrew]
  calc
    uniformProb Ω (fun x ↦ f x ≤ μ - μ / 2)
        ≤ uniformVar Ω f / (μ / 2) ^ 2 :=
          uniformProb_chebyshev_lower hΩ f hhalf
    _ ≤ μ / (μ / 2) ^ 2 := by
          gcongr
          exact var_card_unblockedColors_le_expect hL K
    _ = 4 / μ := by
          field_simp
          ring

/-! ### Analytic exponential bounds and AM-GM lower bound (`main.tex:164-170`) -/

/-- Weighted 2-point AM-GM monotonicity: `(1 - 1 / t) ^ t ≤ (1 - 1 / m) ^ m` for `1 < t ≤ m`. -/
theorem one_sub_inv_rpow_le_pow {t : ℝ} {m : ℕ} (ht : 1 < t) (htm : t ≤ (m : ℝ)) :
    (1 - 1 / t) ^ t ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have ht_pos : 0 < t := by linarith
  have hz0 : 0 ≤ 1 - 1 / t := by
    rw [sub_nonneg, div_le_one ht_pos]
    exact ht.le
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then t / (m : ℝ) else 1 - t / (m : ℝ)
  let z : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 - 1 / t else 1
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    dsimp only [w]
    split_ifs
    · exact div_nonneg ht_pos.le hm_pos.le
    · rw [sub_nonneg, div_le_one hm_pos]
      exact htm
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
    simp [Fin.sum_univ_two, w]
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := by
    intro i _
    dsimp only [z]
    split_ifs
    · exact hz0
    · exact zero_le_one
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 2))
    w z hw_nonneg hw_sum hz_nonneg
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, w, z] at hamgm
  norm_num at hamgm
  rw [← one_div] at hamgm
  have harith : t / (m : ℝ) * (1 - 1 / t) + (1 - t / (m : ℝ)) = 1 - 1 / (m : ℝ) := by
    field_simp
    ring
  rw [harith] at hamgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hz0 _) hamgm m
  rw [← Real.rpow_natCast ((1 - 1 / t) ^ (t / (m : ℝ))) m,
    ← Real.rpow_mul hz0, div_mul_cancel₀ t hm_pos.ne'] at hpow
  exact hpow

/-- Elementary logarithm bound `exp(-(t / (t - 1))) ≤ (1 - 1 / t) ^ t` for `1 < t`
(`main.tex:168`). -/
theorem exp_neg_div_le_one_sub_inv_rpow {t : ℝ} (ht : 1 < t) :
    Real.exp (-(t / (t - 1))) ≤ (1 - 1 / t) ^ t := by
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  have hx_eq : 1 - 1 / t = (t - 1) / t := by
    field_simp
  have hx_pos : 0 < 1 - 1 / t := by
    rw [hx_eq]
    positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hx_pos
  have hinv : 1 - (1 - 1 / t)⁻¹ = -1 / (t - 1) := by
    rw [hx_eq, inv_div]
    field_simp
    ring
  rw [hinv] at hlog
  have hmul : -(t / (t - 1)) ≤ Real.log (1 - 1 / t) * t := by
    have hm := mul_le_mul_of_nonneg_right hlog ht_pos.le
    linarith [show (-1 / (t - 1)) * t = -(t / (t - 1)) by ring]
  rw [Real.rpow_def_of_pos hx_pos]
  exact Real.exp_le_exp.mpr hmul

/-- AM-GM and double-product reordering lower bound (`main.tex:166-169`):
for any nonempty palette subset `M` and index set `J` of size `#J ≤ Δ` with all `#(L i) > t > 1`,
`∑ j ∈ M, ∏_{i ∈ J : j ∈ L i} (1 - 1 / |L i|) ≥ #M * exp(-(t / (t - 1)) * Δ / #M)`. -/
theorem sum_prod_one_sub_inv_ge {ι α : Type*} [DecidableEq α]
    {M : Finset α} (hM : M.Nonempty)
    {J : Finset ι} {L : ι → Finset α} {t : ℝ} {Δ : ℕ}
    (ht : 1 < t) (hJΔ : #J ≤ Δ) (hJL : ∀ i ∈ J, t < (#(L i) : ℝ)) :
    (#M : ℝ) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#M : ℝ)) ≤
      ∑ j ∈ M, ∏ i ∈ J.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ)) := by
  have hM_pos : (0 : ℝ) < (#M : ℝ) := Nat.cast_pos.mpr hM.card_pos
  let z : α → ℝ := fun j ↦ ∏ i ∈ J.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ))
  let w : α → ℝ := fun _ ↦ 1 / (#M : ℝ)
  have hfactor_pos : ∀ i ∈ J, 0 < 1 - 1 / (#(L i) : ℝ) := by
    intro i hi
    have hLi : 1 < (#(L i) : ℝ) := lt_trans ht (hJL i hi)
    have hLi0 : (0 : ℝ) < (#(L i) : ℝ) := by linarith
    rw [sub_pos, div_lt_one hLi0]
    exact hLi
  have hz_nonneg : ∀ j ∈ M, 0 ≤ z j := by
    intro j _
    apply Finset.prod_nonneg
    intro i hi
    exact (hfactor_pos i (Finset.mem_filter.mp hi).1).le
  have hw_nonneg : ∀ j ∈ M, 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_sum : ∑ j ∈ M, w j = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hamgm := Real.geom_mean_le_arith_mean_weighted M w z hw_nonneg hw_sum hz_nonneg
  have hprod_rpow :
      ∏ j ∈ M, z j ^ w j = (∏ j ∈ M, z j) ^ (1 / (#M : ℝ)) := by
    simp only [w]
    rw [← Real.finsetProd_rpow M z hz_nonneg (1 / (#M : ℝ))]
  have hsum_w : ∑ j ∈ M, w j * z j = (1 / (#M : ℝ)) * ∑ j ∈ M, z j := by
    simp only [w, ← Finset.mul_sum]
  rw [hprod_rpow, hsum_w] at hamgm
  have hamgm' : (#M : ℝ) * (∏ j ∈ M, z j) ^ (1 / (#M : ℝ)) ≤ ∑ j ∈ M, z j := by
    have hm := mul_le_mul_of_nonneg_left hamgm hM_pos.le
    have hcancel : (#M : ℝ) * (1 / (#M : ℝ) * ∑ j ∈ M, z j) = ∑ j ∈ M, z j := by
      field_simp
    linarith
  have hreorder :
      ∏ j ∈ M, z j =
        ∏ i ∈ J, (1 - 1 / (#(L i) : ℝ)) ^ #(M.filter (fun j ↦ j ∈ L i)) := by
    simp only [z, Finset.prod_filter]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter, Finset.prod_const]
  have hfactor_ge : ∀ i ∈ J,
      Real.exp (-(t / (t - 1))) ≤
        (1 - 1 / (#(L i) : ℝ)) ^ #(M.filter (fun j ↦ j ∈ L i)) := by
    intro i hi
    have hLi_gt : t < (#(L i) : ℝ) := hJL i hi
    have hLi_pos : (0 : ℝ) < (#(L i) : ℝ) := by linarith
    have h1_le : 1 - 1 / (#(L i) : ℝ) ≤ 1 := by
      have hdiv_nonneg : 0 ≤ 1 / (#(L i) : ℝ) := by positivity
      linarith
    have hcard_le : #(M.filter (fun j ↦ j ∈ L i)) ≤ #(L i) := by
      apply Finset.card_le_card
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    calc
      Real.exp (-(t / (t - 1)))
          ≤ (1 - 1 / t) ^ t := exp_neg_div_le_one_sub_inv_rpow ht
      _ ≤ (1 - 1 / (#(L i) : ℝ)) ^ #(L i) :=
          one_sub_inv_rpow_le_pow ht hLi_gt.le
      _ ≤ (1 - 1 / (#(L i) : ℝ)) ^ #(M.filter (fun j ↦ j ∈ L i)) :=
          pow_le_pow_of_le_one (hfactor_pos i hi).le h1_le hcard_le
  have hexp_le_one : Real.exp (-(t / (t - 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ht1 : 0 < t - 1 := by linarith
    have hdiv : 0 < t / (t - 1) := by positivity
    linarith
  have hprod_ge :
      Real.exp (-(t / (t - 1)) * (Δ : ℝ)) ≤ ∏ j ∈ M, z j := by
    rw [hreorder]
    calc
      Real.exp (-(t / (t - 1)) * (Δ : ℝ))
          = (Real.exp (-(t / (t - 1)))) ^ Δ := by
            rw [← Real.exp_nat_mul]
            ring_nf
      _ ≤ (Real.exp (-(t / (t - 1)))) ^ #J :=
          pow_le_pow_of_le_one (Real.exp_pos _).le hexp_le_one hJΔ
      _ = ∏ _i ∈ J, Real.exp (-(t / (t - 1))) := by
          rw [Finset.prod_const]
      _ ≤ ∏ i ∈ J, (1 - 1 / (#(L i) : ℝ)) ^ #(M.filter (fun j ↦ j ∈ L i)) := by
          gcongr with i hi
          exact hfactor_ge i hi
  have hrpow_ge :
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#M : ℝ)) ≤
        (∏ j ∈ M, z j) ^ (1 / (#M : ℝ)) := by
    calc
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#M : ℝ))
          = (Real.exp (-(t / (t - 1)) * (Δ : ℝ))) ^ (1 / (#M : ℝ)) := by
            rw [← Real.exp_mul]
            ring_nf
      _ ≤ (∏ j ∈ M, z j) ^ (1 / (#M : ℝ)) := by
          apply Real.rpow_le_rpow (Real.exp_pos _).le hprod_ge
          positivity
  calc
    (#M : ℝ) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#M : ℝ))
        ≤ (#M : ℝ) * (∏ j ∈ M, z j) ^ (1 / (#M : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_ge hM_pos.le
    _ ≤ ∑ j ∈ M, z j := hamgm'

/-! ### Conditioning on small lists (`main.tex:164-170`) -/

/-- Exact conditional expectation of `|𝐗|` given the values assigned to all small-list indices
`I_small = {i ∈ I : |L_i| ≤ t}`, matching the displayed formula on `main.tex:165`. -/
theorem condExpect_card_unblockedColors_eq {ι α : Type*} [DecidableEq α]
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty)
    (K : Finset α) (t : ℝ)
    (x_small : ↥(I.filter (fun i ↦ (#(L i) : ℝ) ≤ t)) → α)
    (hx_small : x_small ∈ productSampleSpace (I.filter (fun i ↦ (#(L i) : ℝ) ≤ t)) L) :
    let I_small := I.filter (fun i ↦ (#(L i) : ℝ) ≤ t)
    let I_large := I.filter (fun i ↦ t < (#(L i) : ℝ))
    let B := K.filter (fun j ↦ ∃ i : ↥I_small, x_small i = j)
    let proj_small : (↥I → α) → (↥I_small → α) :=
      fun x i ↦ x ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
    uniformExpect ((productSampleSpace I L).filter (fun x ↦ proj_small x = x_small))
        (fun x ↦ (#(unblockedColors K I x) : ℝ)) =
      ∑ j ∈ K \ B, ∏ i ∈ I_large.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ)) := by
  classical
  intro I_small I_large B proj_small
  have hL_large : ∀ i ∈ I_large, (L i).Nonempty :=
    fun i hi ↦ hL i (Finset.mem_filter.mp hi).1
  rw [← expect_card_unblockedColors hL_large (K \ B)]
  let merge : (↥I_large → α) → (↥I → α) := fun y i ↦
    if hsmall : (#(L i.1) : ℝ) ≤ t then
      x_small ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hsmall⟩⟩
    else
      y ⟨i.1, Finset.mem_filter.mpr ⟨i.2, lt_of_not_ge hsmall⟩⟩
  let S_fib := (productSampleSpace I L).filter (fun x ↦ proj_small x = x_small)
  have hmerge_mem : ∀ y ∈ productSampleSpace I_large L, merge y ∈ S_fib := by
    intro y hy
    rw [Finset.mem_filter, mem_productSampleSpace]
    rw [mem_productSampleSpace] at hx_small hy
    refine ⟨?_, ?_⟩
    · intro i
      dsimp only [merge]
      split_ifs with hsmall
      · exact hx_small ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hsmall⟩⟩
      · exact hy ⟨i.1, Finset.mem_filter.mpr ⟨i.2, lt_of_not_ge hsmall⟩⟩
    · ext i
      have hsmall : (#(L i.1) : ℝ) ≤ t := (Finset.mem_filter.mp i.2).2
      simp [proj_small, merge, hsmall]
  have hmerge_inj : ∀ y₁ ∈ productSampleSpace I_large L, ∀ y₂ ∈ productSampleSpace I_large L,
      merge y₁ = merge y₂ → y₁ = y₂ := by
    intro y₁ _ y₂ _ hEq
    ext i
    have hgt : ¬ (#(L i.1) : ℝ) ≤ t := not_le.mpr (Finset.mem_filter.mp i.2).2
    have hi := congrFun hEq ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
    simpa [merge, hgt] using hi
  have hmerge_surj : ∀ x ∈ S_fib,
      ∃ y, ∃ (_ : y ∈ productSampleSpace I_large L), merge y = x := by
    intro x hx
    obtain ⟨hxΩ, hxproj⟩ := Finset.mem_filter.mp hx
    rw [mem_productSampleSpace] at hxΩ
    refine ⟨fun i ↦ x ⟨i.1, (Finset.mem_filter.mp i.2).1⟩, ?_, ?_⟩
    · rw [mem_productSampleSpace]
      intro i
      exact hxΩ ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
    · ext i
      dsimp only [merge]
      split_ifs with hsmall
      · have hp := congrFun hxproj ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hsmall⟩⟩
        simpa [proj_small] using hp.symm
      · rfl
  have hunblocked : ∀ y ∈ productSampleSpace I_large L,
      unblockedColors K I (merge y) = unblockedColors (K \ B) I_large y := by
    intro y _
    ext j
    simp only [mem_unblockedColors, Finset.mem_sdiff, B, Finset.mem_filter, not_and, not_exists]
    constructor
    · intro ⟨hjK, hall⟩
      refine ⟨⟨hjK, fun _ i hiEq ↦ ?_⟩, fun i ↦ ?_⟩
      · have hsmall : (#(L i.1) : ℝ) ≤ t := (Finset.mem_filter.mp i.2).2
        have hm := hall ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
        simp only [merge, hsmall, ↓reduceDIte] at hm
        exact hm hiEq
      · have hgt : ¬ (#(L i.1) : ℝ) ≤ t := not_le.mpr (Finset.mem_filter.mp i.2).2
        have hm := hall ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
        simpa [merge, hgt] using hm
    · intro ⟨⟨hjK, hnotB⟩, hlarge⟩
      refine ⟨hjK, fun i ↦ ?_⟩
      dsimp only [merge]
      split_ifs with hsmall
      · exact hnotB hjK ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hsmall⟩⟩
      · exact hlarge ⟨i.1, Finset.mem_filter.mpr ⟨i.2, lt_of_not_ge hsmall⟩⟩
  change uniformExpect S_fib (fun x ↦ (#(unblockedColors K I x) : ℝ)) = _
  have hcard1 : ∀ x : ↥I → α,
      (#(unblockedColors K I x) : ℝ) =
        ∑ j ∈ K, (if j ∈ unblockedColors K I x then (1 : ℝ) else 0) := by
    intro x
    have hflt : unblockedColors K I x = K.filter (fun j ↦ j ∈ unblockedColors K I x) := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj ↦ ⟨(mem_unblockedColors K I x j).mp hj |>.1, hj⟩, fun h ↦ h.2⟩
    conv_lhs => rw [hflt]
    simp only [Finset.sum_boole]
  have hcard2 : ∀ y : ↥I_large → α,
      (#(unblockedColors (K \ B) I_large y) : ℝ) =
        ∑ j ∈ K, (if j ∈ unblockedColors (K \ B) I_large y then (1 : ℝ) else 0) := by
    intro y
    have hflt : unblockedColors (K \ B) I_large y =
        K.filter (fun j ↦ j ∈ unblockedColors (K \ B) I_large y) := by
      ext j
      simp only [Finset.mem_filter]
      refine ⟨fun hj ↦ ⟨?_, hj⟩, fun h ↦ h.2⟩
      exact (Finset.mem_sdiff.mp ((mem_unblockedColors (K \ B) I_large y j).mp hj).1).1
    conv_lhs => rw [hflt]
    simp only [Finset.sum_boole]
  simp_rw [hcard1, hcard2, uniformExpect_sum, ← uniformProb_eq_uniformExpect_indicator]
  have hcard_eq : #S_fib = #(productSampleSpace I_large L) := by
    symm
    exact Finset.card_bij (fun y _ ↦ merge y) hmerge_mem hmerge_inj hmerge_surj
  apply Finset.sum_congr rfl
  intro j _
  rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div, hcard_eq]
  congr 2
  symm
  refine Finset.card_bij (fun y _ ↦ merge y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hmerge_mem y hy.1, by rw [hunblocked y hy.1]; exact hy.2⟩
  · intro y₁ hy₁ y₂ hy₂ hEq
    exact hmerge_inj y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hEq
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨y, hy, rfl⟩ := hmerge_surj x hx.1
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, by rw [← hunblocked y hy]; exact hx.2⟩, rfl⟩

/-- Complete coupon-collector expectation lower bound (`main.tex:160-170`):
if `#I ≤ Δ`, `k ≤ #K`, `1 < t`, and at most `b < k` lists have size `≤ t`, then
`𝔼[|𝐗|] ≥ (k - b) * exp(-(t / (t - 1)) * Δ / (k - b))`. -/
theorem expect_card_unblockedColors_ge {ι α : Type*}
    {I : Finset ι} {L : ι → Finset α} (hL : ∀ i ∈ I, (L i).Nonempty)
    {K : Finset α} {k Δ : ℕ} {t b : ℝ}
    (hk : k ≤ #K) (hIΔ : #I ≤ Δ) (ht : 1 < t) (hbk : b < (k : ℝ))
    (hsmall_le : (#(I.filter (fun i ↦ (#(L i) : ℝ) ≤ t)) : ℝ) ≤ b) :
    ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) ≤
      uniformExpect (productSampleSpace I L) (fun x ↦ (#(unblockedColors K I x) : ℝ)) := by
  classical
  let I_small := I.filter (fun i ↦ (#(L i) : ℝ) ≤ t)
  let I_large := I.filter (fun i ↦ t < (#(L i) : ℝ))
  let proj_small : (↥I → α) → (↥I_small → α) :=
    fun x i ↦ x ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
  set Ω := productSampleSpace I L
  have hΩ : Ω.Nonempty := productSampleSpace_nonempty hL
  rw [← uniformExpect_fiber_decomp Ω proj_small (fun x ↦ (#(unblockedColors K I x) : ℝ))]
  set C := ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))
  have hkb_pos : 0 < (k : ℝ) - b := by linarith
  have hfiber_ge : ∀ x_small ∈ Ω.image proj_small,
      C ≤ uniformExpect (Ω.filter (fun x ↦ proj_small x = x_small))
        (fun x ↦ (#(unblockedColors K I x) : ℝ)) := by
    intro x_small hx_img
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx_img
    have hx_small_mem : proj_small x₀ ∈ productSampleSpace I_small L := by
      rw [mem_productSampleSpace]
      rw [mem_productSampleSpace] at hx₀
      intro i
      exact hx₀ ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
    let B := K.filter (fun j ↦ ∃ i : ↥I_small, proj_small x₀ i = j)
    have hcond := condExpect_card_unblockedColors_eq hL K t (proj_small x₀) hx_small_mem
    dsimp only at hcond
    rw [hcond]
    have hB_le_small : #B ≤ #I_small := by
      have hsub : B ⊆ Finset.univ.image (proj_small x₀) := by
        intro j hj
        obtain ⟨_, i, rfl⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      calc
        #B ≤ #(Finset.univ.image (proj_small x₀)) := Finset.card_le_card hsub
        _ ≤ #(Finset.univ : Finset ↥I_small) := Finset.card_image_le
        _ = #I_small := by simp
    have hB_le_b : (#B : ℝ) ≤ b :=
      (Nat.cast_le.mpr hB_le_small).trans hsmall_le
    have hKB_ge : (k : ℝ) - b ≤ (#(K \ B) : ℝ) := by
      have hsubB : B ⊆ K := Finset.filter_subset _ _
      have hc : #(K \ B) + #B = #K := Finset.card_sdiff_add_card_eq_card hsubB
      have hcr : (#(K \ B) : ℝ) + (#B : ℝ) = (#K : ℝ) := by exact_mod_cast hc
      have hkr : (k : ℝ) ≤ (#K : ℝ) := by exact_mod_cast hk
      linarith
    have hKB_pos : 0 < (#(K \ B) : ℝ) := lt_of_lt_of_le hkb_pos hKB_ge
    have hKB_ne : (K \ B).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hKB_pos)
    have hIlarge_le : #I_large ≤ Δ :=
      (Finset.card_le_card (Finset.filter_subset _ I)).trans hIΔ
    have hIlarge_gt : ∀ i ∈ I_large, t < (#(L i) : ℝ) :=
      fun _ hi ↦ (Finset.mem_filter.mp hi).2
    have hsum_ge := sum_prod_one_sub_inv_ge hKB_ne ht hIlarge_le hIlarge_gt
    have hexp_mono :
        Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) ≤
          Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#(K \ B) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hdiv_le :
          (t / (t - 1) * (Δ : ℝ)) / (#(K \ B) : ℝ) ≤
            (t / (t - 1) * (Δ : ℝ)) / ((k : ℝ) - b) := by
        apply div_le_div_of_nonneg_left _ hkb_pos hKB_ge
        have ht1 : 0 < t - 1 := by linarith
        positivity
      have hneg1 :
          -(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) =
            -((t / (t - 1) * (Δ : ℝ)) / ((k : ℝ) - b)) := by
        ring
      have hneg2 :
          -(t / (t - 1)) * (Δ : ℝ) / (#(K \ B) : ℝ) =
            -((t / (t - 1) * (Δ : ℝ)) / (#(K \ B) : ℝ)) := by
        ring
      rw [hneg1, hneg2]
      exact neg_le_neg hdiv_le
    calc
      C = ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := rfl
      _ ≤ (#(K \ B) : ℝ) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / (#(K \ B) : ℝ)) :=
          mul_le_mul hKB_ge hexp_mono (Real.exp_pos _).le hKB_pos.le
      _ ≤ ∑ j ∈ K \ B, ∏ i ∈ I_large.filter (fun i ↦ j ∈ L i), (1 - 1 / (#(L i) : ℝ)) :=
          hsum_ge
  have hprob_sum : ∑ x_small ∈ Ω.image proj_small,
      uniformProb Ω (fun x ↦ proj_small x = x_small) = 1 := by
    have h1 := uniformExpect_fiber_decomp Ω proj_small (fun _ ↦ (1 : ℝ))
    rw [uniformExpect_const hΩ] at h1
    have hterm : ∀ x_small ∈ Ω.image proj_small,
        uniformProb Ω (fun x ↦ proj_small x = x_small) *
          uniformExpect (Ω.filter (fun x ↦ proj_small x = x_small)) (fun _ ↦ (1 : ℝ)) =
        uniformProb Ω (fun x ↦ proj_small x = x_small) := by
      intro x_small hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      have hne : (Ω.filter (fun x ↦ proj_small x = proj_small x₀)).Nonempty :=
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
      rw [uniformExpect_const hne, mul_one]
    rw [Finset.sum_congr rfl hterm] at h1
    exact h1
  calc
    C = C * 1 := (mul_one C).symm
    _ = C * ∑ x_small ∈ Ω.image proj_small,
          uniformProb Ω (fun x ↦ proj_small x = x_small) := by
        rw [hprob_sum]
    _ = ∑ x_small ∈ Ω.image proj_small,
          uniformProb Ω (fun x ↦ proj_small x = x_small) * C := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x_small _
        ring
    _ ≤ ∑ x_small ∈ Ω.image proj_small,
          uniformProb Ω (fun x ↦ proj_small x = x_small) *
            uniformExpect (Ω.filter (fun x ↦ proj_small x = x_small))
              (fun x ↦ (#(unblockedColors K I x) : ℝ)) := by
        apply Finset.sum_le_sum
        intro x_small hx
        exact mul_le_mul_of_nonneg_left (hfiber_ge x_small hx) (uniformProb_nonneg _ _)

end Papers.arxiv_2111_06214
