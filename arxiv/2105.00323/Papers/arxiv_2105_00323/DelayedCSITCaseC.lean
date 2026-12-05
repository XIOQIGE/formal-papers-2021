module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.DelayedCSITCaseCBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Sided Delayed-CSIT (DN) Case C Operational Achievability

This module establishes the operational achievability of the full delayed-CSIT capacity region in
Case C ($\epsilon_1 > 0$, one-sided delayed CSIT from $\mathsf{Rx}_1$ with non-blind cache-index
knowledge) of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai, *"Content Delivery
over Broadcast Erasure Channels with Distributed Random Cache"* (`arXiv:2105.00323v1`), under
standard Lean axioms:

1. **Case C corner point achievability**:
   `delayedCSITCorner_mem_operationalCapacityOneSidedDelayedCSITNonBlind`.
2. **Full delayed-CSIT capacity region achievability**:
   `delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITNonBlind` and
   `delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITNonBlind`.

## Source correspondence

In `Hetro_BIC.tex` (`\label{Section:Section:Achievability_BIC_DN}`,
lines 52–133) and `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Finite-Horizon Concentration Helpers and Operational Achievability -/

section CaseCAchievability

private lemma uncachedBitCount_fin_append {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) :
    uncachedBitCount (Fin.append f g) = uncachedBitCount f + uncachedBitCount g := by
  have h := cachedBitCount_fin_append f g
  have h1 := cachedBitCount_add_uncachedBitCount (Fin.append f g)
  have h2 := cachedBitCount_add_uncachedBitCount f
  have h3 := cachedBitCount_add_uncachedBitCount g
  omega

private lemma card_filter_emb_eq_image {L n : ℕ} (emb : Fin L ↪ Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun u : Fin L ↦ P (emb u)).card =
      ((Finset.univ.image emb).filter P).card := by
  refine Finset.card_bij (fun u _ ↦ emb u)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu ⊢
      exact ⟨⟨u, rfl⟩, hu⟩)
    (fun _ _ _ _ h ↦ emb.injective h)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨u, rfl⟩, hP⟩
      exact ⟨u, hP, rfl⟩)

private lemma card_filter_lt_emb_eq_image {T n : ℕ} (emb : Fin T ↪ Fin n) (Tlow : ℕ)
    (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun u : Fin T ↦ u.1 < Tlow).filter fun u ↦ P (emb u)).card =
      (((Finset.univ.filter fun u : Fin T ↦ u.1 < Tlow).image emb).filter P).card := by
  refine Finset.card_bij (fun u _ ↦ emb u)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu ⊢
      exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩)
    (fun _ _ _ _ h ↦ emb.injective h)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨u, hu, rfl⟩, hP⟩
      exact ⟨u, ⟨hu, hP⟩, rfl⟩)

private lemma sum_bad_e2_uncached_zero {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if uncachedBitCount g.e₂ = 0 then 0 else
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ 0
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 le_rfl (by norm_num) g).toReal) = 0 := by
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases h0 : uncachedBitCount g.e₂ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [uncachedBitCount_def, Finset.card_eq_zero] at h0
    obtain ⟨ℓ, hℓ⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    have hpi0 : iidBernoulliPMF m₁ 0 le_rfl (by norm_num) g.e₂ = 0 := by
      rw [iidBernoulliPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])
    simp [globalStateCachePMF_apply, hpi0]

private lemma sum_bad_e2_cached_zero {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if cachedBitCount g.e₂ = 0 then 0 else
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ 1
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 (by norm_num) le_rfl g).toReal) = 0 := by
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases h0 : cachedBitCount g.e₂ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [cachedBitCount_def, Finset.card_eq_zero] at h0
    obtain ⟨ℓ, hℓ⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    have hpi0 : iidBernoulliPMF m₁ 1 (by norm_num) le_rfl g.e₂ = 0 := by
      rw [iidBernoulliPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])
    simp [globalStateCachePMF_apply, hpi0]

private lemma sum_bad_s11_uncached_zero {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    {δ₂ ε₁ ε₂ : ℝ} (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) = 0 then 0 else
        (globalStateCachePMF n m₁ m₂ 0 δ₂ ε₁ ε₂
          le_rfl (by norm_num) hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal) = 0 := by
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases h0 : uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [uncachedBitCount_def, Finset.card_eq_zero] at h0
    obtain ⟨u₁, hu₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
    have hpi0 : iidBernoulliPMF n 0 le_rfl (by norm_num) g.s₁ = 0 := by
      rw [iidBernoulliPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (caseCPhaseIEmb hT u₁)) (by simp [hu₁])
    simp [globalStateCachePMF_apply, hpi0]

private lemma caseC_phaseIV_excursions_tail {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ}
    (hT : T₁ + T₂ + T₃ + T₄ ≤ n) {δ₁ δ₂ ε₁ ε₂ Δ₁ Δ₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    let q : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)
    ∑ g : GlobalStateCache n m₁ m₂,
      (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
      (if δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) : ℝ) +
            Δ₁ + Δ₂ + 1 ≤
          ((Finset.univ.filter fun j :
              Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁))) ↦
            g.s₂ (caseCPhaseIEmb hT (caseCFalseEmb (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) j)) =
                false ∧
              ∃ u₄ : Fin T₄,
                arqStepIndex (fun v ↦ g.s₁ (caseCPhaseIVEmb hT v)) u₄ = j.1 ∧
                  g.s₂ (caseCPhaseIVEmb hT u₄) = true).card : ℝ)
        then (1 : ℝ) else 0) ≤
      (T₁ : ℝ) / (4 * Δ₁ ^ 2) + (T₄ : ℝ) / Δ₂ ^ 2 := by
  intro q
  let F : (Fin T₁ → Bool) → (Fin T₄ → Bool) → (Fin T₁ → Bool) → (Fin T₄ → Bool) → ℝ :=
    fun s₁₁ s₁₄ s₂₁ s₂₄ ↦
      if δ₂ * q * (uncachedBitCount s₁₁ : ℝ) + Δ₁ + Δ₂ + 1 ≤
          ((Finset.univ.filter fun j : Fin (uncachedBitCount s₁₁) ↦
            s₂₁ (caseCFalseEmb s₁₁ j) = false ∧
              ∃ u₄ : Fin T₄, arqStepIndex s₁₄ u₄ = j.1 ∧ s₂₄ u₄ = true).card : ℝ)
        then (1 : ℝ) else 0
  rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ _ ↦
    F (fun u₁ ↦ s₁ (caseCPhaseIEmb hT u₁)) (fun u₄ ↦ s₁ (caseCPhaseIVEmb hT u₄))
      (fun u₁ ↦ s₂ (caseCPhaseIEmb hT u₁)) (fun u₄ ↦ s₂ (caseCPhaseIVEmb hT u₄)))]
  simp_rw [← Finset.sum_mul,
    (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one,
    (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
  have hs₂ (s₁ : Fin n → Bool) :
      ∑ s₂ : Fin n → Bool, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          F (fun u₁ ↦ s₁ (caseCPhaseIEmb hT u₁)) (fun u₄ ↦ s₁ (caseCPhaseIVEmb hT u₄))
            (fun u₁ ↦ s₂ (caseCPhaseIEmb hT u₁)) (fun u₄ ↦ s₂ (caseCPhaseIVEmb hT u₄)) =
        ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
          ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
            F (fun u₁ ↦ s₁ (caseCPhaseIEmb hT u₁)) (fun u₄ ↦ s₁ (caseCPhaseIVEmb hT u₄))
              s₂₁ s₂₄ :=
    sum_iidBernoulliPMF_disjoint_slices hδ₂0 hδ₂1 (caseCPhaseIEmb hT) (caseCPhaseIVEmb hT)
      (caseCPhaseIEmb_ne_IV hT) _
  simp_rw [hs₂]
  rw [sum_iidBernoulliPMF_disjoint_slices hδ₁0 hδ₁1.le (caseCPhaseIEmb hT) (caseCPhaseIVEmb hT)
    (caseCPhaseIEmb_ne_IV hT)
    (fun s₁₁ s₁₄ ↦ ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
      ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal * F s₁₁ s₁₄ s₂₁ s₂₄)]
  have hinner (s₁₁ : Fin T₁ → Bool) :
      ∑ s₁₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₁ hδ₁0 hδ₁1.le s₁₄).toReal *
        ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
          ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
            F s₁₁ s₁₄ s₂₁ s₂₄ ≤
        (T₁ : ℝ) / (4 * Δ₁ ^ 2) + (T₄ : ℝ) / Δ₂ ^ 2 := by
    have hswap (s₁₄ : Fin T₄ → Bool) :
        ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
          ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
            F s₁₁ s₁₄ s₂₁ s₂₄ =
          ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
            ∑ knownA : Fin (uncachedBitCount s₁₁) → Bool,
              (iidBernoulliPMF (uncachedBitCount s₁₁) δ₂ hδ₂0 hδ₂1 knownA).toReal *
                (if δ₂ * q * (uncachedBitCount s₁₁ : ℝ) + Δ₁ + Δ₂ + 1 ≤
                    ((Finset.univ.filter fun j : Fin (uncachedBitCount s₁₁) ↦
                      knownA j = false ∧
                        ∃ u₄ : Fin T₄, arqStepIndex s₁₄ u₄ = j.1 ∧ s₂₄ u₄ = true).card : ℝ)
                  then (1 : ℝ) else 0) := by
      have hcomm :
          ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
            ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
              F s₁₁ s₁₄ s₂₁ s₂₄ =
            ∑ s₂₄ : Fin T₄ → Bool, (iidBernoulliPMF T₄ δ₂ hδ₂0 hδ₂1 s₂₄).toReal *
              ∑ s₂₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₂ hδ₂0 hδ₂1 s₂₁).toReal *
                F s₁₁ s₁₄ s₂₁ s₂₄ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s₂₄ _ ↦ Finset.sum_congr rfl fun s₂₁ _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun s₂₄ _ ↦ congrArg _ ?_
      rw [iidBernoulliPMF_def, iidBernoulliPMF_def]
      exact sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ₂ hδ₂0 hδ₂1) (caseCFalseEmb s₁₁)
        (fun knownA ↦ if δ₂ * q * (uncachedBitCount s₁₁ : ℝ) + Δ₁ + Δ₂ + 1 ≤
            ((Finset.univ.filter fun j : Fin (uncachedBitCount s₁₁) ↦
              knownA j = false ∧
                ∃ u₄ : Fin T₄, arqStepIndex s₁₄ u₄ = j.1 ∧ s₂₄ u₄ = true).card : ℝ)
          then (1 : ℝ) else 0)
    simp_rw [hswap]
    refine (arq_uncached_hit_excursions_tail hδ₁0 hδ₁1 hδ₂0 hδ₂1 hδ₂0 hδ₂1 hΔ₁ hΔ₂).trans ?_
    have hle : (uncachedBitCount s₁₁ : ℝ) ≤ (T₁ : ℝ) := Nat.cast_le.mpr (uncachedBitCount_le s₁₁)
    have hd : (uncachedBitCount s₁₁ : ℝ) / (4 * Δ₁ ^ 2) ≤ (T₁ : ℝ) / (4 * Δ₁ ^ 2) :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  calc
    _ ≤ ∑ s₁₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ₁ hδ₁0 hδ₁1.le s₁₁).toReal *
          ((T₁ : ℝ) / (4 * Δ₁ ^ 2) + (T₄ : ℝ) / Δ₂ ^ 2) :=
      Finset.sum_le_sum fun s₁₁ _ ↦ mul_le_mul_of_nonneg_left (hinner s₁₁) ENNReal.toReal_nonneg
    _ = (T₁ : ℝ) / (4 * Δ₁ ^ 2) + (T₄ : ℝ) / Δ₂ ^ 2 := by
      rw [← Finset.sum_mul, (iidBernoulliPMF T₁ δ₁ hδ₁0 hδ₁1.le).sum_toReal_eq_one, one_mul]

private lemma caseC_s1_s2_slice_chebyshev {n m₁ m₂ L : ℕ} {δ₁ δ₂ ε₁ ε₂ Δ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (emb : Fin L ↪ Fin n) (pred : Bool → Bool → Bool) (hΔ : 0 < Δ) :
    let q : ℝ := ∑ b₁ : Bool, ∑ b₂ : Bool,
      (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) * (if pred b₁ b₂ then 1 else 0)
    ∑ g : GlobalStateCache n m₁ m₂,
      (if Δ ≤ |(((Finset.univ.filter fun u : Fin L ↦
            pred (g.s₁ (emb u)) (g.s₂ (emb u)) = true).card : ℝ) - (L : ℝ) * q)| then
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal else 0) ≤
      (L : ℝ) / (4 * Δ ^ 2) := by
  intro q
  have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (Finset.univ.image emb) pred hΔ
  have hcard : (Finset.univ.image emb).card = L := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have hfilt (g : GlobalStateCache n m₁ m₂) :
      (Finset.univ.filter fun u : Fin L ↦ pred (g.s₁ (emb u)) (g.s₂ (emb u)) = true).card =
        ((Finset.univ.image emb).filter fun x ↦ pred (g.s₁ x) (g.s₂ x) = true).card :=
    card_filter_emb_eq_image emb (fun x ↦ pred (g.s₁ x) (g.s₂ x) = true)
  rw [hcard] at hc
  dsimp only [q]
  simp_rw [hfilt]
  exact hc

private def caseCGood {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (T₄low : ℕ) (δ₁ δ₂ ε₁ ε₂ γ : ℝ) (g : GlobalStateCache n m₁ m₂) : Prop :=
  let I₄low : Finset (Fin T₄) := Finset.univ.filter fun u₄ : Fin T₄ ↦ u₄.1 < T₄low
  let eI := caseCPhaseIEmb hT
  let eII := caseCPhaseIIEmb hT
  let eIII := caseCPhaseIIIEmb hT
  let eIV := caseCPhaseIVEmb hT
  let q := (1 - δ₂) / (1 - δ₁ * δ₂)
  (((uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ) ∧
      (ε₂ = 0 → uncachedBitCount g.e₂ = 0)) ∧
    ((cachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * (1 - ε₂) + γ * (n : ℝ) ∧
      (ε₂ = 1 → cachedBitCount g.e₂ = 0))) ∧
  (((uncachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * ε₁ + γ * (n : ℝ)) ∧
    ((cachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * (1 - ε₁) + γ * (n : ℝ))) ∧
  ((((T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤ (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ∧
      (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤ (T₁ : ℝ) * δ₁ + γ * (n : ℝ) ∧
      (δ₁ = 0 → uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) = 0)) ∧
    ((T₂ : ℝ) * (1 - δ₁ * δ₂) - γ * (n : ℝ) ≤
      (cachedBitCount (fun u₂ ↦ g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ))) ∧
    (((uncachedBitCount (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) ≤
      (T₂ : ℝ) * ((1 - δ₁) * δ₂) + γ * (n : ℝ)) ∧
    ((T₃ : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₃ ↦ g.s₁ (eIII u₃)) : ℝ)))) ∧
  (((T₃ : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₃ ↦ g.s₂ (eIII u₃)) : ℝ)) ∧
    ((T₄ : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₄ ↦ g.s₁ (eIV u₄)) : ℝ))) ∧
  (((((I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card : ℝ) ≤
      (T₄low : ℝ) * (1 - δ₁) + γ * (n : ℝ)) ∧
    ((T₄low : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
      ((I₄low.filter fun u₄ ↦ g.s₂ (eIV u₄) = true).card : ℝ))) ∧
    (((Finset.univ.filter fun j : Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
      g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
        ∃ u₄ : Fin T₄, arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
          g.s₂ (eIV u₄) = true).card : ℝ) ≤
      δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) + 2 * γ * (n : ℝ) + 1))

private noncomputable instance instDecidableCaseCGood {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ}
    (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (T₄low : ℕ) (δ₁ δ₂ ε₁ ε₂ γ : ℝ)
    (g : GlobalStateCache n m₁ m₂) :
    Decidable (caseCGood hT T₄low δ₁ δ₂ ε₁ ε₂ γ g) := by
  dsimp only [caseCGood]; infer_instance

private lemma caseC_good_tail_bound {n m₁ m₂ T₁ T₂ T₃ T₄ T₄low : ℕ}
    (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n)
    (hT₁ : T₁ ≤ n) (hT₂ : T₂ ≤ n) (hT₃ : T₃ ≤ n) (hT₄ : T₄ ≤ n) (hT₄low : T₄low ≤ T₄)
    (hn : 1 ≤ n) {δ₁ δ₂ ε₁ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (hγ : 0 < γ) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if caseCGood hT T₄low δ₁ δ₂ ε₁ ε₂ γ g then 0
        else (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 g).toReal) ≤
      (5 / γ ^ 2) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT₄low_le_n : T₄low ≤ n := hT₄low.trans hT₄
  let I₄low : Finset (Fin T₄) := Finset.univ.filter fun u₄ : Fin T₄ ↦ u₄.1 < T₄low
  have hI₄low_card : I₄low.card = T₄low := dnCardFilterLtEq hT₄low
  let eI := caseCPhaseIEmb hT
  let eII := caseCPhaseIIEmb hT
  let eIII := caseCPhaseIIIEmb hT
  let eIV := caseCPhaseIVEmb hT
  let q := (1 - δ₂) / (1 - δ₁ * δ₂)
  let P1 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ) ∧
      (ε₂ = 0 → uncachedBitCount g.e₂ = 0)
  let P2 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (cachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * (1 - ε₂) + γ * (n : ℝ) ∧
      (ε₂ = 1 → cachedBitCount g.e₂ = 0)
  let P3 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (uncachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * ε₁ + γ * (n : ℝ)
  let P4 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (cachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * (1 - ε₁) + γ * (n : ℝ)
  let P5 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤ (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ∧
      (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤ (T₁ : ℝ) * δ₁ + γ * (n : ℝ) ∧
      (δ₁ = 0 → uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) = 0)
  let P6 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₂ : ℝ) * (1 - δ₁ * δ₂) - γ * (n : ℝ) ≤
      (cachedBitCount (fun u₂ ↦ g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ)
  let P7 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (uncachedBitCount (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) ≤
      (T₂ : ℝ) * ((1 - δ₁) * δ₂) + γ * (n : ℝ)
  let P8 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₃ : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₃ ↦ g.s₁ (eIII u₃)) : ℝ)
  let P9 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₃ : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₃ ↦ g.s₂ (eIII u₃)) : ℝ)
  let P10 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₄ : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount (fun u₄ ↦ g.s₁ (eIV u₄)) : ℝ)
  let P11 (g : GlobalStateCache n m₁ m₂) : Prop :=
    ((I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card : ℝ) ≤
      (T₄low : ℝ) * (1 - δ₁) + γ * (n : ℝ)
  let P12 (g : GlobalStateCache n m₁ m₂) : Prop :=
    (T₄low : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
      ((I₄low.filter fun u₄ ↦ g.s₂ (eIV u₄) = true).card : ℝ)
  let P13 (g : GlobalStateCache n m₁ m₂) : Prop :=
    ((Finset.univ.filter fun j : Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
      g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
        ∃ u₄ : Fin T₄, arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
          g.s₂ (eIV u₄) = true).card : ℝ) ≤
      δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) + 2 * γ * (n : ℝ) + 1
  let PG := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hB (K : ℕ) (hK : K ≤ n) :
      (K : ℝ) / (4 * (γ * (n : ℝ)) ^ 2) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)).trans_eq ?_
    field_simp [hn_pos.ne', hγ.ne']
  have ht1 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P1 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have ha : ∑ g : GlobalStateCache n m₁ m₂,
        (if (uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ) then 0
          else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
      have hc := globalStateCachePMF_e2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 false (mul_pos hγ hn_pos)
      simp only [Bool.false_eq_true, ↓reduceIte, ← uncachedBitCount_def] at hc
      refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        _ _ _ (fun g hg ↦ le_trans (by linarith) (le_abs_self _)) (hc.trans (hB m₁ hm₁))
    have hb : ∑ g : GlobalStateCache n m₁ m₂,
        (if (ε₂ = 0 → uncachedBitCount g.e₂ = 0) then 0 else (PG g).toReal) ≤ 0 := by
      by_cases hε : ε₂ = 0
      · subst hε
        have := sum_bad_e2_uncached_zero (n := n) (m₁ := m₁) (m₂ := m₂)
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1
        simpa [PG] using this.le
      · simp [hε]
    linarith [dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun g ↦ (uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ))
      (fun g ↦ ε₂ = 0 → uncachedBitCount g.e₂ = 0)]
  have ht2 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P2 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have ha : ∑ g : GlobalStateCache n m₁ m₂,
        (if (cachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * (1 - ε₂) + γ * (n : ℝ) then 0
          else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
      have hc := globalStateCachePMF_e2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 true (mul_pos hγ hn_pos)
      simp only [↓reduceIte, ← cachedBitCount_def] at hc
      refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        _ _ _ (fun g hg ↦ le_trans (by linarith) (le_abs_self _)) (hc.trans (hB m₁ hm₁))
    have hb : ∑ g : GlobalStateCache n m₁ m₂,
        (if (ε₂ = 1 → cachedBitCount g.e₂ = 0) then 0 else (PG g).toReal) ≤ 0 := by
      by_cases hε : ε₂ = 1
      · subst hε
        have := sum_bad_e2_cached_zero (n := n) (m₁ := m₁) (m₂ := m₂)
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1
        simpa [PG] using this.le
      · simp [hε]
    linarith [dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun g ↦ (cachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * (1 - ε₂) + γ * (n : ℝ))
      (fun g ↦ ε₂ = 1 → cachedBitCount g.e₂ = 0)]
  have ht3 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P3 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := globalStateCachePMF_e1_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 false (mul_pos hγ hn_pos)
    simp only [Bool.false_eq_true, ↓reduceIte, ← uncachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P3 _ _ (fun g hg ↦ by dsimp [P3] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB m₂ hm₂))
  have ht4 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P4 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := globalStateCachePMF_e1_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 true (mul_pos hγ hn_pos)
    simp only [↓reduceIte, ← cachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P4 _ _ (fun g hg ↦ by dsimp [P4] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB m₂ hm₂))
  have ht5 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P5 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have ha : ∑ g : GlobalStateCache n m₁ m₂,
        (if (T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤ (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ∧
            (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤ (T₁ : ℝ) * δ₁ + γ * (n : ℝ)
          then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
      have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eI (fun b₁ _ ↦ !b₁)
        (mul_pos hγ hn_pos)
      have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
            (if !b₁ then (1 : ℝ) else 0)) = δ₁ := by simp; ring
      rw [hq] at hc
      have hfilt (g : GlobalStateCache n m₁ m₂) :
          (Finset.univ.filter fun u₁ : Fin T₁ ↦ (!g.s₁ (eI u₁)) = true).card =
            uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) := by
        simp [uncachedBitCount_def]
      simp_rw [hfilt] at hc
      refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        _ _ _ (fun g hg ↦ by
          by_cases h1 : (T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤
              (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ)
          · have h2 : ¬(uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤
                (T₁ : ℝ) * δ₁ + γ * (n : ℝ) := fun h2 ↦ hg ⟨h1, h2⟩
            exact le_trans (by linarith) (le_abs_self _)
          · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
        (hc.trans (hB T₁ hT₁))
    have hb : ∑ g : GlobalStateCache n m₁ m₂,
        (if (δ₁ = 0 → uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) = 0) then 0
          else (PG g).toReal) ≤ 0 := by
      by_cases hδ : δ₁ = 0
      · subst hδ
        have := sum_bad_s11_uncached_zero hT (m₁ := m₁) (m₂ := m₂)
          hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
        simpa [PG, eI] using this.le
      · simp [hδ]
    have hstep := dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun g ↦ (T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤
          (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ∧
        (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤ (T₁ : ℝ) * δ₁ + γ * (n : ℝ))
      (fun g ↦ δ₁ = 0 → uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) = 0)
    have hrew : ∀ g : GlobalStateCache n m₁ m₂,
        (if P5 g then 0 else (PG g).toReal) =
        (if ((T₁ : ℝ) * δ₁ - γ * (n : ℝ) ≤ (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ∧
            (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤ (T₁ : ℝ) * δ₁ + γ * (n : ℝ)) ∧
            (δ₁ = 0 → uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) = 0)
          then 0 else (PG g).toReal) := fun g ↦ by
      by_cases h : P5 g <;> simp [P5, and_assoc] at h ⊢
    simp_rw [hrew]; linarith
  have ht6 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P6 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eII (fun b₁ b₂ ↦ b₁ || b₂)
      (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if (b₁ || b₂) then (1 : ℝ) else 0)) = 1 - δ₁ * δ₂ := by simp; ring
    rw [hq] at hc
    simp_rw [← cachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P6 _ _ (fun g hg ↦ by
        rw [abs_sub_comm]; dsimp [P6] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₂ hT₂))
  have ht7 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P7 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eII (fun b₁ b₂ ↦ b₁ && !b₂)
      (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if (b₁ && !b₂) then (1 : ℝ) else 0)) = (1 - δ₁) * δ₂ := by simp
    rw [hq] at hc
    have hfilt (g : GlobalStateCache n m₁ m₂) :
        (Finset.univ.filter fun u₂ : Fin T₂ ↦
            (g.s₁ (eII u₂) && !g.s₂ (eII u₂)) = true).card =
          uncachedBitCount (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) := by
      rw [uncachedBitCount_def]
      congr 1; ext u₂; cases g.s₁ (eII u₂) <;> cases g.s₂ (eII u₂) <;> simp
    simp_rw [hfilt] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P7 _ _ (fun g hg ↦ by dsimp [P7] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₂ hT₂))
  have ht8 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P8 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eIII (fun b₁ _ ↦ b₁)
      (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by simp; ring
    rw [hq] at hc
    simp_rw [← cachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P8 _ _ (fun g hg ↦ by
        rw [abs_sub_comm]; dsimp [P8] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₃ hT₃))
  have ht9 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P9 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eIII (fun _ b₂ ↦ b₂)
      (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if b₂ then (1 : ℝ) else 0)) = 1 - δ₂ := by simp; ring
    rw [hq] at hc
    simp_rw [← cachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P9 _ _ (fun g hg ↦ by
        rw [abs_sub_comm]; dsimp [P9] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₃ hT₃))
  have ht10 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P10 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := caseC_s1_s2_slice_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 eIV (fun b₁ _ ↦ b₁)
      (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by simp; ring
    rw [hq] at hc
    simp_rw [← cachedBitCount_def] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P10 _ _ (fun g hg ↦ by
        rw [abs_sub_comm]; dsimp [P10] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₄ hT₄))
  have ht11 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P11 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 (I₄low.image eIV)
      (fun b₁ _ ↦ b₁) (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by simp; ring
    have hcard : (I₄low.image eIV).card = T₄low := by
      rw [Finset.card_image_of_injective _ eIV.injective, hI₄low_card]
    rw [hq, hcard] at hc
    have hfilt11 (g : GlobalStateCache n m₁ m₂) :
        ((I₄low.image eIV).filter fun x ↦ g.s₁ x = true).card =
          (I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card :=
      (card_filter_lt_emb_eq_image eIV T₄low (fun x ↦ g.s₁ x = true)).symm
    simp_rw [hfilt11] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P11 _ _ (fun g hg ↦ by dsimp [P11] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₄low hT₄low_le_n))
  have ht12 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P12 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 (I₄low.image eIV)
      (fun _ b₂ ↦ b₂) (mul_pos hγ hn_pos)
    have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
          (if b₂ then (1 : ℝ) else 0)) = 1 - δ₂ := by simp; ring
    have hcard : (I₄low.image eIV).card = T₄low := by
      rw [Finset.card_image_of_injective _ eIV.injective, hI₄low_card]
    rw [hq, hcard] at hc
    have hfilt12 (g : GlobalStateCache n m₁ m₂) :
        ((I₄low.image eIV).filter fun x ↦ g.s₂ x = true).card =
          (I₄low.filter fun u₄ ↦ g.s₂ (eIV u₄) = true).card :=
      (card_filter_lt_emb_eq_image eIV T₄low (fun x ↦ g.s₂ x = true)).symm
    simp_rw [hfilt12] at hc
    refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      P12 _ _ (fun g hg ↦ by
        rw [abs_sub_comm]; dsimp [P12] at hg; exact le_trans (by linarith) (le_abs_self _))
      (hc.trans (hB T₄low hT₄low_le_n))
  have ht13 : ∑ g : GlobalStateCache n m₁ m₂,
      (if P13 g then 0 else (PG g).toReal) ≤ (5 / (4 * γ ^ 2)) / (n : ℝ) := by
    have hrew : ∑ g : GlobalStateCache n m₁ m₂,
        (if P13 g then 0 else (PG g).toReal) ≤
        ∑ g : GlobalStateCache n m₁ m₂, (PG g).toReal *
          (if δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) +
                γ * (n : ℝ) + γ * (n : ℝ) + 1 ≤
              ((Finset.univ.filter fun j : Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
                g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
                  ∃ u₄ : Fin T₄, arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
                    g.s₂ (eIV u₄) = true).card : ℝ)
            then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      by_cases hp : P13 g
      · simp only [hp, ↓reduceIte]; split_ifs <;> simp [ENNReal.toReal_nonneg]
      · dsimp [P13] at hp
        have hge : δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) +
            γ * (n : ℝ) + γ * (n : ℝ) + 1 ≤
            ((Finset.univ.filter fun j : Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
              g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
                ∃ u₄ : Fin T₄, arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
                  g.s₂ (eIV u₄) = true).card : ℝ) := by linarith
        simp [P13, hp, hge]
    refine hrew.trans ?_
    refine (caseC_phaseIV_excursions_tail hT hδ₁0 hδ₁1 hδ₂0 hδ₂1.le
      hε₁0 hε₁1 hε₂0 hε₂1 (mul_pos hγ hn_pos) (mul_pos hγ hn_pos)).trans ?_
    have h2 : (T₄ : ℝ) / (γ * (n : ℝ)) ^ 2 ≤ (1 / γ ^ 2) / (n : ℝ) := by
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hT₄) (by positivity)).trans_eq ?_
      field_simp [hn_pos.ne', hγ.ne']
    have hsum13 : (1 / (4 * γ ^ 2)) / (n : ℝ) + (1 / γ ^ 2) / (n : ℝ) =
        (5 / (4 * γ ^ 2)) / (n : ℝ) := by field_simp [hn_pos.ne', hγ.ne']; ring
    linarith [hB T₁ hT₁, h2, hsum13]
  have htot : ∑ g : GlobalStateCache n m₁ m₂,
      (if caseCGood hT T₄low δ₁ δ₂ ε₁ ε₂ γ g then 0 else (PG g).toReal) ≤
      (∑ g, if P1 g then 0 else (PG g).toReal) + (∑ g, if P2 g then 0 else (PG g).toReal) +
      (∑ g, if P3 g then 0 else (PG g).toReal) + (∑ g, if P4 g then 0 else (PG g).toReal) +
      (∑ g, if P5 g then 0 else (PG g).toReal) + (∑ g, if P6 g then 0 else (PG g).toReal) +
      (∑ g, if P7 g then 0 else (PG g).toReal) + (∑ g, if P8 g then 0 else (PG g).toReal) +
      (∑ g, if P9 g then 0 else (PG g).toReal) + (∑ g, if P10 g then 0 else (PG g).toReal) +
      (∑ g, if P11 g then 0 else (PG g).toReal) + (∑ g, if P12 g then 0 else (PG g).toReal) +
      (∑ g, if P13 g then 0 else (PG g).toReal) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hnn : 0 ≤ (PG g).toReal := ENNReal.toReal_nonneg
    have hite : ∀ (Q : Prop) [Decidable Q], 0 ≤ if Q then (0 : ℝ) else (PG g).toReal := fun Q _ ↦ by
      split_ifs <;> linarith
    by_cases hg : caseCGood hT T₄low δ₁ δ₂ ε₁ ε₂ γ g
    · simp only [hg, ↓reduceIte]
      linarith [hite (P1 g), hite (P2 g), hite (P3 g), hite (P4 g), hite (P5 g), hite (P6 g),
        hite (P7 g), hite (P8 g), hite (P9 g), hite (P10 g), hite (P11 g), hite (P12 g),
        hite (P13 g)]
    · simp only [hg, ↓reduceIte]
      have hnot : ¬P1 g ∨ ¬P2 g ∨ ¬P3 g ∨ ¬P4 g ∨ ¬P5 g ∨ ¬P6 g ∨ ¬P7 g ∨ ¬P8 g ∨
          ¬P9 g ∨ ¬P10 g ∨ ¬P11 g ∨ ¬P12 g ∨ ¬P13 g := by
        by_contra hall
        push Not at hall
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hall
        exact hg ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩, ⟨h9, h10⟩, ⟨⟨h11, h12⟩, h13⟩⟩
      rcases hnot with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [h, ↓reduceIte] <;>
        linarith [hite (P1 g), hite (P2 g), hite (P3 g), hite (P4 g), hite (P5 g), hite (P6 g),
          hite (P7 g), hite (P8 g), hite (P9 g), hite (P10 g), hite (P11 g), hite (P12 g),
          hite (P13 g)]
  have hsum_eq : 12 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) + (5 / (4 * γ ^ 2)) / (n : ℝ) ≤
      (5 / γ ^ 2) / (n : ℝ) := by
    have h1 : 12 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) + (5 / (4 * γ ^ 2)) / (n : ℝ) =
        (17 / 4 : ℝ) * (1 / (γ ^ 2 * (n : ℝ))) := by field_simp [hn_pos.ne', hγ.ne']; ring
    have h2 : (5 / γ ^ 2) / (n : ℝ) = (5 : ℝ) * (1 / (γ ^ 2 * (n : ℝ))) := by
      field_simp [hn_pos.ne', hγ.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- **Operational achievability of the Case C corner point `delayedCSITCorner`** under one-sided
non-blind delayed CSIT `operationalCapacityOneSidedDelayedCSITNonBlind` for all
$0 \le \delta_1, \delta_2 < 1$ and $0 \le \epsilon_1, \epsilon_2 \le 1$ with
$\beta_1^{\mathrm{delayed}} \beta_2^{\mathrm{delayed}} < 1$
(`THM:Capacity_Out_BIC_Delayed`, Section V.C). -/
theorem delayedCSITCorner_mem_operationalCapacityOneSidedDelayedCSITNonBlind
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hprod : betaDelayed1 δ₁ δ₂ ε₂ * betaDelayed2 δ₁ δ₂ ε₁ < 1) :
    delayedCSITCorner δ₁ δ₂ ε₁ ε₂ ∈
      operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  have hsub_no : operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 :=
    (operationalCapacityNoCSITBlind_subset_oneSidedBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).trans <|
    (operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
  rcases eq_or_lt_of_le hε₁0 with rfl | hε₁pos
  · rw [delayedCSITCorner_eps1_zero]
    exact (operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
      ((operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
        (dnCaseBCorner_mem_operationalCapacityOneSidedDelayedCSITBlind
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1))
  have h1_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1
  have h1_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have h12_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith only [hδ₁0, hδ₁1, hδ₂0, hδ₂1]
  have hden_pos : 0 < 1 - betaDelayed1 δ₁ δ₂ ε₂ * betaDelayed2 δ₁ δ₂ ε₁ := sub_pos.mpr hprod
  generalize hR₁_def : (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).1 = R₁
  generalize hR₂_def : (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2 = R₂
  have hcorner_eq : delayedCSITCorner δ₁ δ₂ ε₁ ε₂ = (R₁, R₂) :=
    Prod.ext hR₁_def hR₂_def
  have haC₁ : betaDelayed1 δ₁ δ₂ ε₂ * (1 - δ₁) ≤ 1 - δ₂ := by
    rw [betaDelayed1_def]
    have hle1 : 1 - δ₁ ≤ 1 - δ₁ * δ₂ := by nlinarith only [hδ₁0, hδ₂1]
    have h1 : (1 - δ₂) / (1 - δ₁ * δ₂) * (1 - δ₁) ≤ 1 - δ₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h12_pos]
      exact mul_le_mul_of_nonneg_left hle1 h1_δ₂.le
    nlinarith only [h1, hε₂0, hε₂1, mul_nonneg (div_nonneg h1_δ₂.le h12_pos.le) h1_δ₁.le]
  have hbC₂ : betaDelayed2 δ₁ δ₂ ε₁ * (1 - δ₂) ≤ 1 - δ₁ := by
    rw [betaDelayed2_def]
    have hle2 : 1 - δ₂ ≤ 1 - δ₁ * δ₂ := by nlinarith only [hδ₂0, hδ₁1]
    have h1 : (1 - δ₁) / (1 - δ₁ * δ₂) * (1 - δ₂) ≤ 1 - δ₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h12_pos]
      exact mul_le_mul_of_nonneg_left hle2 h1_δ₁.le
    nlinarith only [h1, hε₁0, hε₁1, mul_nonneg (div_nonneg h1_δ₁.le h12_pos.le) h1_δ₂.le]
  have hmemQ := quadCorner_mem_quadRegion haC₁ hbC₂ hprod
  rw [← delayedCSITCorner_def, hcorner_eq] at hmemQ
  have hmem_quad := mem_quadRegion_iff.mp hmemQ.1
  have hR₁_nn : 0 ≤ R₁ := hmem_quad.1
  have hR₂_nn : 0 ≤ R₂ := hmem_quad.2.1
  have hEq1 : betaDelayed1 δ₁ δ₂ ε₂ * R₁ + R₂ = 1 - δ₂ := hmemQ.2.1
  have hEq2 : R₁ + betaDelayed2 δ₁ δ₂ ε₁ * R₂ = 1 - δ₁ := hmemQ.2.2
  have hR₁_le1 : R₁ ≤ 1 := by
    linarith [hmem_quad.2.2.2,
      mul_nonneg (betaDelayed2_nonneg hδ₁1.le hδ₂0 hδ₂1 hε₁0) hR₂_nn]
  have hR₂_le1 : R₂ ≤ 1 := by
    linarith [hmem_quad.2.2.1,
      mul_nonneg (betaDelayed1_nonneg hδ₁0 hδ₁1 hδ₂1.le hε₂0) hR₁_nn]
  clear hmemQ hmem_quad hR₁_def hR₂_def
  rcases eq_or_lt_of_le hR₁_nn with hR₁z | hR₁pos
  · have hR₂eq : R₂ = 1 - δ₂ := by rw [← hR₁z, mul_zero, zero_add] at hEq1; exact hEq1
    rw [hcorner_eq, ← hR₁z, hR₂eq]
    exact hsub_no (bec_rx2_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
  rcases eq_or_lt_of_le hR₂_nn with hR₂z | hR₂pos
  · have hR₁eq : R₁ = 1 - δ₁ := by rw [← hR₂z, mul_zero, add_zero] at hEq2; exact hEq2
    rw [hcorner_eq, hR₁eq, ← hR₂z]
    exact hsub_no (bec_rx1_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
  have h1_ε₂_δ₁ : 0 < 1 - ε₂ + δ₁ * ε₂ := by
    by_contra hle; push Not at hle
    have h1 : 1 - ε₂ = 0 := by nlinarith only [hle, hε₂1, hδ₁0, hε₂0]
    have h2 : δ₁ * ε₂ = 0 := by nlinarith only [hle, hε₂1, hδ₁0, hε₂0]
    have hε₂_eq : ε₂ = 1 := by linarith only [h1]
    have hδ₁_eq : δ₁ = 0 := by rcases mul_eq_zero.mp h2 with h | h <;> linarith only [h, hε₂_eq]
    have hb1_eq : betaDelayed1 δ₁ δ₂ ε₂ = 1 - δ₂ := by
      rw [betaDelayed1_def, hε₂_eq, hδ₁_eq]; simp
    have hb2_eq : betaDelayed2 δ₁ δ₂ ε₁ = ε₁ := by
      rw [betaDelayed2_def, hδ₁_eq]; simp
    have hprod' : (1 - δ₂) * ε₁ < 1 := by simpa [hb1_eq, hb2_eq] using hprod
    have hR₂_eq : (1 - (1 - δ₂) * ε₁) * R₂ = 0 := by
      rw [hb1_eq] at hEq1; rw [hb2_eq, hδ₁_eq, sub_zero] at hEq2
      linear_combination hEq1 - (1 - δ₂) * hEq2
    nlinarith only [hR₂_eq, hprod', hR₂pos]
  have hach := dnCaseC_achieves_delayedCSITCorner hδ₁1.ne
    (ne_of_lt (sub_pos.mp h12_pos)) hden_pos.ne' 1
  rw [hcorner_eq] at hach
  simp only [one_mul] at hach
  have htot1 : dnCaseCTotalTime δ₁ δ₂ ε₁ R₁ R₂ = 1 := hach.1
  have hbal_eq : dnCaseCRx2SuperMsgLength δ₁ ε₁ (dnCaseCPhaseIILength δ₁ δ₂ ε₁ R₂) R₂ =
      dnCaseCRx2TotalEquations δ₁ δ₂ ε₂ (dnCaseCPhaseILength ε₂ R₁)
        (dnCaseCPhaseIILength δ₁ δ₂ ε₁ R₂) R₁ := hach.2
  rw [operationalCapacityOneSidedDelayedCSITNonBlind_def]
  let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 10)
  let seq : ℕ → ℝ × ℝ := fun k ↦
    ((1 - 2 * τ k - (1 - δ₂) * τ k / 4) * R₁, (1 - (7 / 2 : ℝ) * τ k) * R₂)
  have hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0) := by
    refine ((tendsto_const_div_nat_atTop (1 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 10)).congr fun k ↦ ?_
    dsimp [τ]
    push_cast
    rfl
  have hlim : Filter.Tendsto seq Filter.atTop (nhds (delayedCSITCorner δ₁ δ₂ ε₁ ε₂)) := by
    rw [hcorner_eq]
    have h1 : Filter.Tendsto (fun k ↦ (seq k).1) Filter.atTop (nhds R₁) := by
      have hsc : Filter.Tendsto (fun k ↦ 1 - 2 * τ k - (1 - δ₂) * τ k / 4)
          Filter.atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hτ_lim)).sub
          ((tendsto_const_nhds.mul hτ_lim).div_const 4))
      simpa [seq] using hsc.mul_const R₁
    have h2 : Filter.Tendsto (fun k ↦ (seq k).2) Filter.atTop (nhds R₂) := by
      have hsc : Filter.Tendsto (fun k ↦ 1 - (7 / 2 : ℝ) * τ k) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hτ_lim)
      simpa [seq] using hsc.mul_const R₂
    exact h1.prodMk_nhds h2
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  set t := τ k
  have ht_pos : 0 < t := by dsimp [t, τ]; positivity
  have ht_lt : t < 1 / 8 := by
    dsimp [t, τ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  set η := (1 - δ₂) * t / 4
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ t / 4 := by dsimp [η]; nlinarith only [hδ₂0, ht_pos]
  set r₁ := (1 - 2 * t - η) * R₁
  set r₂ := (1 - (7 / 2 : ℝ) * t) * R₂
  have hr₁0 : 0 ≤ r₁ := mul_nonneg (by linarith only [ht_lt, hη_le]) hR₁_nn
  have hr₂0 : 0 ≤ r₂ := mul_nonneg (by linarith only [ht_lt]) hR₂_nn
  have hr₁_le1 : r₁ ≤ 1 := by
    calc
      r₁ = (1 - 2 * t - η) * R₁ := rfl
      _ ≤ 1 * 1 := mul_le_mul (by linarith only [ht_pos, hη_pos]) hR₁_le1 hR₁_nn zero_le_one
      _ = 1 := one_mul 1
  have hr₂_le1 : r₂ ≤ 1 := by
    calc
      r₂ = (1 - (7 / 2 : ℝ) * t) * R₂ := rfl
      _ ≤ 1 * 1 := mul_le_mul (by linarith only [ht_pos]) hR₂_le1 hR₂_nn zero_le_one
      _ = 1 := one_mul 1
  set α₁ := (1 - 2 * t) * (ε₂ * R₁)
  set α₂ := (1 - 3 * t) * (ε₁ * R₂ / (1 - δ₁ * δ₂))
  set α₃ := (1 - 2 * t + η) * ((1 - ε₂) * R₁ / (1 - δ₁))
  set α₄ := (1 - 2 * t + η) * (δ₁ * ε₂ * R₁ / (1 - δ₁))
  set α₄low := (1 - 2 * t - η) * (δ₁ * ε₂ * R₁ / (1 - δ₁))
  have hα₁0 : 0 ≤ α₁ := mul_nonneg (by linarith only [ht_lt]) (mul_nonneg hε₂0 hR₁_nn)
  have hα₂0 : 0 ≤ α₂ :=
    mul_nonneg (by linarith only [ht_lt]) (div_nonneg (mul_nonneg hε₁pos.le hR₂_nn) h12_pos.le)
  have hα₃0 : 0 ≤ α₃ :=
    mul_nonneg (by linarith only [ht_lt, hη_pos])
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hε₂1) hR₁_nn) h1_δ₁.le)
  have hα₄0 : 0 ≤ α₄ :=
    mul_nonneg (by linarith only [ht_lt, hη_pos])
      (div_nonneg (mul_nonneg (mul_nonneg hδ₁0 hε₂0) hR₁_nn) h1_δ₁.le)
  have hα₄low0 : 0 ≤ α₄low :=
    mul_nonneg (by linarith only [ht_lt, hη_le])
      (div_nonneg (mul_nonneg (mul_nonneg hδ₁0 hε₂0) hR₁_nn) h1_δ₁.le)
  have hα₄low_le : α₄low ≤ α₄ :=
    mul_le_mul_of_nonneg_right (by linarith only [hη_pos])
      (div_nonneg (mul_nonneg (mul_nonneg hδ₁0 hε₂0) hR₁_nn) h1_δ₁.le)
  have hα_sum_le : α₁ + α₂ + α₃ + α₄ ≤ 1 := by
    have hsum_eq := dnCaseC_total_time_eq hδ₁1.ne δ₂ ε₁ ε₂ R₁ R₂
    rw [htot1] at hsum_eq
    have h1 : α₁ ≤ (1 - 2 * t + η) * dnCaseCPhaseILength ε₂ R₁ := by
      rw [dnCaseCPhaseILength_def]
      exact mul_le_mul_of_nonneg_right (by linarith only [hη_pos]) (mul_nonneg hε₂0 hR₁_nn)
    have h2 : α₂ ≤ (1 - 2 * t + η) * dnCaseCPhaseIILength δ₁ δ₂ ε₁ R₂ := by
      rw [dnCaseCPhaseIILength_def]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht_pos, hη_pos])
        (div_nonneg (mul_nonneg hε₁pos.le hR₂_nn) h12_pos.le)
    have h3 : α₃ = (1 - 2 * t + η) * dnCaseCPhaseIIILength δ₁ ε₂ R₁ := by
      rw [dnCaseCPhaseIIILength_def]
    have h4 : α₄ = (1 - 2 * t + η) * dnCaseCPhaseIVLength δ₁ ε₂ R₁ := by
      rw [dnCaseCPhaseIVLength_def]
    have hsum_le : α₁ + α₂ + α₃ + α₄ ≤ (1 - 2 * t + η) * 1 := by
      calc α₁ + α₂ + α₃ + α₄
        _ ≤ (1 - 2 * t + η) * dnCaseCPhaseILength ε₂ R₁ +
              (1 - 2 * t + η) * dnCaseCPhaseIILength δ₁ δ₂ ε₁ R₂ +
              (1 - 2 * t + η) * dnCaseCPhaseIIILength δ₁ ε₂ R₁ +
              (1 - 2 * t + η) * dnCaseCPhaseIVLength δ₁ ε₂ R₁ := by linarith only [h1, h2, h3, h4]
        _ = (1 - 2 * t + η) * (dnCaseCPhaseILength ε₂ R₁ + dnCaseCPhaseIILength δ₁ δ₂ ε₁ R₂ +
              dnCaseCPhaseIIILength δ₁ ε₂ R₁ + dnCaseCPhaseIVLength δ₁ ε₂ R₁) := by ring
        _ = (1 - 2 * t + η) * 1 := by rw [hsum_eq]
    linarith only [hsum_le, ht_pos, hη_le]
  set q := (1 - δ₂) / (1 - δ₁ * δ₂)
  have hq0 : 0 ≤ q := div_nonneg h1_δ₂.le h12_pos.le
  set C := (1 - ε₂) * R₁ * ((1 - δ₂) / (1 - δ₁))
  set A := δ₁ * ε₂ * R₁ * ((1 - δ₂) / (1 - δ₁))
  set B := δ₁ * ε₂ * R₁ * (δ₂ * q)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (sub_nonneg.mpr hε₂1) hR₁_nn)
    (div_nonneg h1_δ₂.le h1_δ₁.le)
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hδ₁0 hε₂0) hR₁_nn)
    (div_nonneg h1_δ₂.le h1_δ₁.le)
  have hCA_pos : 0 < C + A := by
    have hCA_eq : C + A = (1 - ε₂ + δ₁ * ε₂) * R₁ * ((1 - δ₂) / (1 - δ₁)) := by
      dsimp [C, A]; ring
    rw [hCA_eq]
    exact mul_pos (mul_pos h1_ε₂_δ₁ hR₁pos) (div_pos h1_δ₂ h1_δ₁)
  have hAB_ge : (1 - δ₂) * A ≤ A - B := by
    have hdiff : A - B = q * A := by
      dsimp [A, B, q]
      field_simp [h1_δ₁.ne', h12_pos.ne']
      ring
    rw [hdiff]
    have hq_ge : 1 - δ₂ ≤ q := by
      dsimp [q]
      rw [le_div_iff₀ h12_pos]
      nlinarith only [h1_δ₂, mul_nonneg hδ₁0 hδ₂0]
    exact mul_le_mul_of_nonneg_right hq_ge hA0
  set S_super := (t + η) * C + (3 / 4 : ℝ) * (1 - δ₂) * t * A
  have hS_super_pos : 0 < S_super := by
    have hmin_pos : 0 < min (t + η) ((3 / 4 : ℝ) * (1 - δ₂) * t) :=
      lt_min (by linarith only [ht_pos, hη_pos]) (by positivity)
    have hle : min (t + η) ((3 / 4 : ℝ) * (1 - δ₂) * t) * (C + A) ≤ S_super := by
      dsimp [S_super]
      nlinarith only [hC0, hA0, min_le_left (t + η) ((3 / 4 : ℝ) * (1 - δ₂) * t),
        min_le_right (t + η) ((3 / 4 : ℝ) * (1 - δ₂) * t)]
    exact lt_of_lt_of_le (mul_pos hmin_pos hCA_pos) hle
  set s1 := if ε₂ = 0 then (1 : ℝ) else η * ε₂ * R₁
  set s3 := if ε₂ = 1 then (1 : ℝ) else 2 * η * (1 - ε₂) * R₁
  set s4 := if δ₁ = 0 ∨ ε₂ = 0 then (1 : ℝ) else η * δ₁ * ε₂ * R₁
  have hs1_pos : 0 < s1 := by
    dsimp [s1]; split_ifs with h
    · norm_num
    · exact mul_pos (mul_pos hη_pos (lt_of_le_of_ne hε₂0 (Ne.symm h))) hR₁pos
  have hs3_pos : 0 < s3 := by
    dsimp [s3]; split_ifs with h
    · norm_num
    · exact mul_pos (mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne hε₂1 h))) hR₁pos
  have hs4_pos : 0 < s4 := by
    dsimp [s4]; split_ifs with h
    · norm_num
    · push Not at h
      exact mul_pos (mul_pos (mul_pos hη_pos (lt_of_le_of_ne hδ₁0 (Ne.symm h.1)))
        (lt_of_le_of_ne hε₂0 (Ne.symm h.2))) hR₁pos
  have hs2_pos : 0 < (t / 2) * ε₁ * R₂ := by positivity
  set γ := min (min (s1 / 4) (s3 / 4)) (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12))
  have hγ_pos : 0 < γ :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hγ_s1 : 4 * γ ≤ s1 := by
    dsimp [γ]; linarith [min_le_left (min (s1 / 4) (s3 / 4))
      (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)),
      min_le_left (s1 / 4) (s3 / 4)]
  have hγ_s3 : 4 * γ ≤ s3 := by
    dsimp [γ]; linarith [min_le_left (min (s1 / 4) (s3 / 4))
      (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)),
      min_le_right (s1 / 4) (s3 / 4)]
  have hγ_s4 : 4 * γ ≤ s4 := by
    dsimp [γ]; linarith [min_le_right (min (s1 / 4) (s3 / 4))
      (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)),
      min_le_left (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12),
      min_le_left (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)]
  have hγ_s2 : 4 * γ ≤ (t / 2) * ε₁ * R₂ := by
    dsimp [γ]; linarith [min_le_right (min (s1 / 4) (s3 / 4))
      (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)),
      min_le_left (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12),
      min_le_right (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)]
  have hγ_sup : 12 * γ ≤ S_super := by
    dsimp [γ]; linarith [min_le_right (min (s1 / 4) (s3 / 4))
      (min (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)),
      min_le_right (min (s4 / 4) (((t / 2) * ε₁ * R₂) / 4)) (S_super / 12)]
  let N₀ : ℕ := Nat.ceil (4 / γ) + 1
  let m₁ : ℕ → ℕ := fun n ↦ Nat.floor (r₁ * (n : ℝ))
  let m₂ : ℕ → ℕ := fun n ↦ Nat.floor (r₂ * (n : ℝ))
  let T₁ : ℕ → ℕ := fun n ↦ Nat.floor (α₁ * (n : ℝ))
  let T₂ : ℕ → ℕ := fun n ↦ Nat.floor (α₂ * (n : ℝ))
  let T₃ : ℕ → ℕ := fun n ↦ Nat.floor (α₃ * (n : ℝ))
  let T₄ : ℕ → ℕ := fun n ↦ Nat.floor (α₄ * (n : ℝ))
  let d : ℕ → ℕ := fun n ↦ Nat.floor (γ * (n : ℝ))
  have hT_le (n : ℕ) : T₁ n + T₂ n + T₃ n + T₄ n ≤ n := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hreal : ((T₁ n + T₂ n + T₃ n + T₄ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 := Nat.floor_le (mul_nonneg hα₁0 hn0)
      have h2 := Nat.floor_le (mul_nonneg hα₂0 hn0)
      have h3 := Nat.floor_le (mul_nonneg hα₃0 hn0)
      have h4 := Nat.floor_le (mul_nonneg hα₄0 hn0)
      nlinarith only [h1, h2, h3, h4, hα_sum_le, hn0]
    exact_mod_cast hreal
  have hex : ∀ n : ℕ, N₀ ≤ n →
      ∃ θ : CaseCCodebook (T₁ n) (T₂ n) (T₃ n) (T₄ n) (m₁ n) (m₂ n),
        rx1AvgErrorProb
            (dnCaseCEnc (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1
              θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1
              θ.2.2.2.2).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ≤
          4 * (1 / 2 : ℝ) ^ d n + 2 * ((5 / γ ^ 2) / (n : ℝ)) ∧
        rx2AvgErrorProb
            (dnCaseCEnc (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1
              θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1
              θ.2.2.2.2).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ≤
          4 * (1 / 2 : ℝ) ^ d n + 2 * ((5 / γ ^ 2) / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h4_le_γn : 4 ≤ γ * (n : ℝ) := by
      have hceil := (Nat.le_ceil (4 / γ)).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn))
      have := (div_le_iff₀ hγ_pos).mp hceil; linarith
    have hm₁_le_n : m₁ n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn_pos.le hr₁_le1)
    have hm₂_le_n : m₂ n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn_pos.le hr₂_le1)
    have hTsum := hT_le n
    have hT₁_le_n : T₁ n ≤ n := by omega
    have hT₂_le_n : T₂ n ≤ n := by omega
    have hT₃_le_n : T₃ n ≤ n := by omega
    have hT₄_le_n : T₄ n ≤ n := by omega
    let T₄low := Nat.floor (α₄low * (n : ℝ))
    have hT₄low_le_T₄ : T₄low ≤ T₄ n :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hα₄low_le hn_pos.le)
    let I₄low : Finset (Fin (T₄ n)) := Finset.univ.filter fun u₄ : Fin (T₄ n) ↦ u₄.1 < T₄low
    let eI := caseCPhaseIEmb (hT_le n)
    let eII := caseCPhaseIIEmb (hT_le n)
    let eIII := caseCPhaseIIIEmb (hT_le n)
    let eIV := caseCPhaseIVEmb (hT_le n)
    refine exists_code_of_typical_ensemble_bound
      (fun θ : CaseCCodebook (T₁ n) (T₂ n) (T₃ n) (T₄ n) (m₁ n) (m₂ n) ↦
        (dnCaseCEnc (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder)
      (fun θ : CaseCCodebook (T₁ n) (T₂ n) (T₃ n) (T₄ n) (m₁ n) (m₂ n) ↦
        (dnCaseCDec (hT_le n) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder)
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
      (caseCGood (hT_le n) T₄low δ₁ δ₂ ε₁ ε₂ γ) (by positivity) ?_ ?_
    · intro w₁ w₂ g ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩, ⟨⟨hp5, hp6⟩, ⟨hp7, hp8⟩⟩,
        ⟨hp9, hp10⟩, ⟨⟨hp11, hp12⟩, hp13⟩⟩
      have hm₁_le : (m₁ n : ℝ) ≤ r₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₁0 hn_pos.le)
      have hm₂_le : (m₂ n : ℝ) ≤ r₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₂0 hn_pos.le)
      have hT₁_le : (T₁ n : ℝ) ≤ α₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hα₁0 hn_pos.le)
      have hT₁_ge : α₁ * (n : ℝ) - 1 ≤ (T₁ n : ℝ) := (Nat.sub_one_lt_floor _).le
      have hT₂_le : (T₂ n : ℝ) ≤ α₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hα₂0 hn_pos.le)
      have hT₂_ge : α₂ * (n : ℝ) - 1 ≤ (T₂ n : ℝ) := (Nat.sub_one_lt_floor _).le
      have hT₃_ge : α₃ * (n : ℝ) - 1 ≤ (T₃ n : ℝ) := (Nat.sub_one_lt_floor _).le
      have hT₄_ge : α₄ * (n : ℝ) - 1 ≤ (T₄ n : ℝ) := (Nat.sub_one_lt_floor _).le
      have hT₄low_le : (T₄low : ℝ) ≤ α₄low * (n : ℝ) := Nat.floor_le (mul_nonneg hα₄low0 hn_pos.le)
      have hT₄low_ge : α₄low * (n : ℝ) - 1 ≤ (T₄low : ℝ) := (Nat.sub_one_lt_floor _).le
      have hd_le : (d n : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ_pos.le hn_pos.le)
      have harq : uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) ≤
          cachedBitCount (fun u₄ ↦ g.s₁ (eIV u₄)) := by
        by_cases h0 : δ₁ = 0 ∨ ε₂ = 0
        · rcases h0 with hδ | hε
          · rw [hp5.2.2 hδ]; exact Nat.zero_le _
          · have hα₁z : α₁ = 0 := by dsimp [α₁]; rw [hε]; ring
            have hT₁z : T₁ n = 0 := by dsimp [T₁]; rw [hα₁z, zero_mul, Nat.floor_zero]
            have hle0 := uncachedBitCount_le (fun u₁ ↦ g.s₁ (eI u₁))
            omega
        · have hs4_eq : s4 = η * δ₁ * ε₂ * R₁ := by dsimp [s4]; simp [h0]
          have hγn4 : 4 * γ * (n : ℝ) ≤ η * δ₁ * ε₂ * R₁ * (n : ℝ) := by
            rw [← hs4_eq]; exact mul_le_mul_of_nonneg_right hγ_s4 hn_pos.le
          have hgap : α₄ * (1 - δ₁) - α₁ * δ₁ = η * δ₁ * ε₂ * R₁ := by
            dsimp [α₄, α₁]; field_simp [h1_δ₁.ne']; ring
          have hreal : (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤
              (cachedBitCount (fun u₄ ↦ g.s₁ (eIV u₄)) : ℝ) := by
            have h1 : (T₁ n : ℝ) * δ₁ ≤ α₁ * (n : ℝ) * δ₁ :=
              mul_le_mul_of_nonneg_right hT₁_le hδ₁0
            have h2 : (α₄ * (n : ℝ) - 1) * (1 - δ₁) ≤ (T₄ n : ℝ) * (1 - δ₁) :=
              mul_le_mul_of_nonneg_right hT₄_ge h1_δ₁.le
            have h3 : (1 - δ₁) ≤ 1 := by linarith only [hδ₁0]
            have hp5u : (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤
                (T₁ n : ℝ) * δ₁ + γ * (n : ℝ) := hp5.2.1
            have hp10' : (T₄ n : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤
                (cachedBitCount (fun u₄ ↦ g.s₁ (eIV u₄)) : ℝ) := hp10
            have hgap_n : α₄ * (n : ℝ) * (1 - δ₁) - α₁ * (n : ℝ) * δ₁ =
                η * δ₁ * ε₂ * R₁ * (n : ℝ) := by linear_combination hgap * (n : ℝ)
            linarith only [h1, h2, h3, hp5u, hp10', hgap_n, hγn4, h4_le_γn]
          exact_mod_cast hreal
      have hA1 : uncachedBitCount g.e₂ = 0 ∨ uncachedBitCount g.e₂ + d n ≤ T₁ n := by
        by_cases hε : ε₂ = 0
        · exact Or.inl (hp1.2 hε)
        · right
          have hs1_eq : s1 = η * ε₂ * R₁ := by dsimp [s1]; simp [hε]
          have hγn1 : 4 * γ * (n : ℝ) ≤ η * ε₂ * R₁ * (n : ℝ) := by
            rw [← hs1_eq]; exact mul_le_mul_of_nonneg_right hγ_s1 hn_pos.le
          have hgap : α₁ - r₁ * ε₂ = η * ε₂ * R₁ := by dsimp [α₁, r₁]; ring
          have hreal : (uncachedBitCount g.e₂ : ℝ) + (d n : ℝ) ≤ (T₁ n : ℝ) := by
            have h1 : (m₁ n : ℝ) * ε₂ ≤ r₁ * (n : ℝ) * ε₂ :=
              mul_le_mul_of_nonneg_right hm₁_le hε₂0
            have hp1' : (uncachedBitCount g.e₂ : ℝ) ≤ (m₁ n : ℝ) * ε₂ + γ * (n : ℝ) := hp1.1
            have hgap_n : α₁ * (n : ℝ) - r₁ * (n : ℝ) * ε₂ = η * ε₂ * R₁ * (n : ℝ) := by
              linear_combination hgap * (n : ℝ)
            linarith only [h1, hp1', hT₁_ge, hd_le, hgap_n, hγn1, h4_le_γn]
          exact_mod_cast hreal
      have hA3 : cachedBitCount g.e₂ = 0 ∨
          cachedBitCount g.e₂ + d n ≤ cachedBitCount (fun u₃ ↦ g.s₁ (eIII u₃)) := by
        by_cases hε : ε₂ = 1
        · exact Or.inl (hp2.2 hε)
        · right
          have hs3_eq : s3 = 2 * η * (1 - ε₂) * R₁ := by dsimp [s3]; simp [hε]
          have hγn3 : 4 * γ * (n : ℝ) ≤ 2 * η * (1 - ε₂) * R₁ * (n : ℝ) := by
            rw [← hs3_eq]; exact mul_le_mul_of_nonneg_right hγ_s3 hn_pos.le
          have hgap : α₃ * (1 - δ₁) - r₁ * (1 - ε₂) = 2 * η * (1 - ε₂) * R₁ := by
            dsimp [α₃, r₁]; field_simp [h1_δ₁.ne']; ring
          have hreal : (cachedBitCount g.e₂ : ℝ) + (d n : ℝ) ≤
              (cachedBitCount (fun u₃ ↦ g.s₁ (eIII u₃)) : ℝ) := by
            have h1 : (m₁ n : ℝ) * (1 - ε₂) ≤ r₁ * (n : ℝ) * (1 - ε₂) :=
              mul_le_mul_of_nonneg_right hm₁_le (sub_nonneg.mpr hε₂1)
            have h2 : (α₃ * (n : ℝ) - 1) * (1 - δ₁) ≤ (T₃ n : ℝ) * (1 - δ₁) :=
              mul_le_mul_of_nonneg_right hT₃_ge h1_δ₁.le
            have h3 : 1 - δ₁ ≤ 1 := by linarith only [hδ₁0]
            have hp2' : (cachedBitCount g.e₂ : ℝ) ≤ (m₁ n : ℝ) * (1 - ε₂) + γ * (n : ℝ) := hp2.1
            have hp8' : (T₃ n : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤
                (cachedBitCount (fun u₃ ↦ g.s₁ (eIII u₃)) : ℝ) := hp8
            have hgap_n : α₃ * (n : ℝ) * (1 - δ₁) - r₁ * (n : ℝ) * (1 - ε₂) =
                2 * η * (1 - ε₂) * R₁ * (n : ℝ) := by linear_combination hgap * (n : ℝ)
            linarith only [h1, h2, h3, hp2', hp8', hd_le, hgap_n, hγn3, h4_le_γn]
          exact_mod_cast hreal
      have hH2 : uncachedBitCount g.e₁ + d n ≤
          cachedBitCount (fun u₂ ↦ g.s₁ (eII u₂) || g.s₂ (eII u₂)) := by
        have hγn2 : 4 * γ * (n : ℝ) ≤ ((t / 2) * ε₁ * R₂) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_s2 hn_pos.le
        have hgap : α₂ * (1 - δ₁ * δ₂) - r₂ * ε₁ = (t / 2) * ε₁ * R₂ := by
          dsimp [α₂, r₂]; field_simp [h12_pos.ne']; ring
        have hreal : (uncachedBitCount g.e₁ : ℝ) + (d n : ℝ) ≤
            (cachedBitCount (fun u₂ ↦ g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) := by
          have h1 : (m₂ n : ℝ) * ε₁ ≤ r₂ * (n : ℝ) * ε₁ :=
            mul_le_mul_of_nonneg_right hm₂_le hε₁pos.le
          have h2 : (α₂ * (n : ℝ) - 1) * (1 - δ₁ * δ₂) ≤ (T₂ n : ℝ) * (1 - δ₁ * δ₂) :=
            mul_le_mul_of_nonneg_right hT₂_ge h12_pos.le
          have h3 : 1 - δ₁ * δ₂ ≤ 1 := by nlinarith only [hδ₁0, hδ₂0]
          have hp3' : (uncachedBitCount g.e₁ : ℝ) ≤ (m₂ n : ℝ) * ε₁ + γ * (n : ℝ) := hp3
          have hp6' : (T₂ n : ℝ) * (1 - δ₁ * δ₂) - γ * (n : ℝ) ≤
              (cachedBitCount (fun u₂ ↦ g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) := hp6
          have hgap_n : α₂ * (n : ℝ) * (1 - δ₁ * δ₂) - r₂ * (n : ℝ) * ε₁ =
              ((t / 2) * ε₁ * R₂) * (n : ℝ) := by linear_combination hgap * (n : ℝ)
          linarith only [h1, h2, h3, hp3', hp6', hd_le, hgap_n, hγn2, h4_le_γn]
        exact_mod_cast hreal
      have hG34 :
          uncachedBitCount
            (Fin.append (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) (fun ℓ ↦ !g.e₁ ℓ)) + d n ≤
          cachedBitCount (fun u₃ ↦ g.s₂ (eIII u₃)) +
            cachedBitCount (arqAlignedActive
              (fun u₄ ↦ g.s₁ (eIV u₄)) (fun u₄ ↦ g.s₂ (eIV u₄))
              (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))) := by
        have hphase4_lb : (α₄low * (1 - δ₂) - (1 - 2 * t) * B) * (n : ℝ) -
            (4 * γ * (n : ℝ) + 2) ≤
            (cachedBitCount (arqAlignedActive
              (fun u₄ ↦ g.s₁ (eIV u₄)) (fun u₄ ↦ g.s₂ (eIV u₄))
              (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))) : ℝ) := by
          by_cases h0 : δ₁ = 0 ∨ ε₂ = 0
          · have hα4z : α₄low = 0 := by
              dsimp [α₄low]; rcases h0 with h | h <;> simp [h]
            have hBz : B = 0 := by
              dsimp [B]; rcases h0 with h | h <;> simp [h]
            rw [hα4z, hBz]; norm_num
            have : (0 : ℝ) ≤ (cachedBitCount (arqAlignedActive
              (fun u₄ ↦ g.s₁ (eIV u₄)) (fun u₄ ↦ g.s₂ (eIV u₄))
              (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))) : ℝ) :=
              Nat.cast_nonneg _
            linarith [mul_pos hγ_pos hn_pos]
          · have hs4_eq : s4 = η * δ₁ * ε₂ * R₁ := by dsimp [s4]; simp [h0]
            have hγn4 : 4 * γ * (n : ℝ) ≤ η * δ₁ * ε₂ * R₁ * (n : ℝ) := by
              rw [← hs4_eq]; exact mul_le_mul_of_nonneg_right hγ_s4 hn_pos.le
            have hlt_s1 : (I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card <
                uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) := by
              have hgap : α₁ * δ₁ - α₄low * (1 - δ₁) = η * δ₁ * ε₂ * R₁ := by
                dsimp [α₁, α₄low]; field_simp [h1_δ₁.ne']; ring
              have hgap_n : α₁ * (n : ℝ) * δ₁ - α₄low * (n : ℝ) * (1 - δ₁) =
                  η * δ₁ * ε₂ * R₁ * (n : ℝ) := by linear_combination hgap * (n : ℝ)
              have h1 : (T₄low : ℝ) * (1 - δ₁) ≤ α₄low * (n : ℝ) * (1 - δ₁) :=
                mul_le_mul_of_nonneg_right hT₄low_le h1_δ₁.le
              have h2 : (α₁ * (n : ℝ) - 1) * δ₁ ≤ (T₁ n : ℝ) * δ₁ :=
                mul_le_mul_of_nonneg_right hT₁_ge hδ₁0
              have hp5l : (T₁ n : ℝ) * δ₁ - γ * (n : ℝ) ≤
                  (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) := hp5.1
              have hp11' : ((I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card : ℝ) ≤
                  (T₄low : ℝ) * (1 - δ₁) + γ * (n : ℝ) := hp11
              have hreal : ((I₄low.filter fun u₄ ↦ g.s₁ (eIV u₄) = true).card : ℝ) <
                  (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) := by
                linarith only [h1, h2, hp5l, hp11', hgap_n, hγn4, h4_le_γn, hδ₁1]
              exact_mod_cast hreal
            have hs2_ge : ((I₄low.filter fun u₄ ↦ g.s₂ (eIV u₄) = true).card : ℝ) ≤
                ((Finset.univ.filter fun u₄ : Fin (T₄ n) ↦
                  arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ <
                    uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) ∧
                    g.s₂ (eIV u₄) = true).card : ℝ) := by
              exact_mod_cast dnCardFilterS2LeOfLtBound
                (fun v ↦ g.s₁ (eIV v)) (fun v ↦ g.s₂ (eIV v)) hlt_s1
            have hpart : (cachedBitCount (arqAlignedActive
                (fun u₄ ↦ g.s₁ (eIV u₄)) (fun u₄ ↦ g.s₂ (eIV u₄))
                (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))) : ℝ) +
                ((Finset.univ.filter fun j : Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
                  g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
                    ∃ u₄ : Fin (T₄ n), arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
                      g.s₂ (eIV u₄) = true).card : ℝ) =
                ((Finset.univ.filter fun u₄ : Fin (T₄ n) ↦
                  arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ <
                    uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) ∧
                    g.s₂ (eIV u₄) = true).card : ℝ) := by
              exact_mod_cast cachedBitCount_arqAlignedActive_add
                (fun v ↦ g.s₁ (eIV v)) (fun v ↦ g.s₂ (eIV v))
                (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))
            have hT4_mul : (α₄low * (n : ℝ) - 1) * (1 - δ₂) ≤ (T₄low : ℝ) * (1 - δ₂) :=
              mul_le_mul_of_nonneg_right hT₄low_ge h1_δ₂.le
            have hδ₂_q_le1 : δ₂ * q ≤ 1 := by
              dsimp [q]; rw [mul_div_assoc', div_le_one h12_pos]
              nlinarith only [sq_nonneg (1 - δ₂), mul_nonneg hδ₂0 h1_δ₁.le]
            have h1_mul : δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤
                (1 - 2 * t) * B * (n : ℝ) + γ * (n : ℝ) := by
              have hT1_d : (T₁ n : ℝ) * δ₁ ≤ α₁ * (n : ℝ) * δ₁ :=
                mul_le_mul_of_nonneg_right hT₁_le hδ₁0
              have hp5u : (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) ≤
                  (T₁ n : ℝ) * δ₁ + γ * (n : ℝ) := hp5.2.1
              have hB_eq : δ₂ * q * (α₁ * (n : ℝ) * δ₁) = (1 - 2 * t) * B * (n : ℝ) := by
                dsimp [α₁, B]; ring
              nlinarith only [hT1_d, hp5u, hB_eq, hδ₂_q_le1, mul_nonneg hδ₂0 hq0,
                mul_pos hγ_pos hn_pos]
            have hp12' : (T₄low : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
                ((I₄low.filter fun u₄ ↦ g.s₂ (eIV u₄) = true).card : ℝ) := hp12
            have hp13' : ((Finset.univ.filter fun j :
                  Fin (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁))) ↦
                  g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)) = false ∧
                    ∃ u₄ : Fin (T₄ n), arqStepIndex (fun v ↦ g.s₁ (eIV v)) u₄ = j.1 ∧
                      g.s₂ (eIV u₄) = true).card : ℝ) ≤
                δ₂ * q * (uncachedBitCount (fun u₁ ↦ g.s₁ (eI u₁)) : ℝ) + 2 * γ * (n : ℝ) + 1 :=
              hp13
            linarith only [hs2_ge, hpart, hT4_mul, h1_mul, hp12', hp13', hδ₂0]
        have hbal_id : (ε₁ * R₂ / (1 - δ₁ * δ₂)) * ((1 - δ₁) * δ₂) + (1 - ε₁) * R₂ =
            C + (A - B) := by
          rw [dnCaseCRx2SuperMsgLength_def, dnCaseCRx2TotalEquations_def,
            dnCaseCPhaseILength_def, dnCaseCPhaseIILength_def] at hbal_eq
          dsimp only [C, A, B, q]
          have hsub : (ε₁ * R₂ / (1 - δ₁ * δ₂)) * (1 - δ₁) + (1 - ε₁) * R₂ -
              (ε₁ * R₂ / (1 - δ₁ * δ₂)) * (1 - δ₁ - δ₂ + δ₁ * δ₂) =
              (1 - ε₂) * R₁ * ((1 - δ₂) / (1 - δ₁)) +
                ε₂ * R₁ * δ₁ * (1 - δ₂) * (1 / (1 - δ₁) - δ₂ / (1 - δ₁ * δ₂)) := by
            linarith only [hbal_eq]
          have hlhs : (ε₁ * R₂ / (1 - δ₁ * δ₂)) * ((1 - δ₁) * δ₂) + (1 - ε₁) * R₂ =
              (ε₁ * R₂ / (1 - δ₁ * δ₂)) * (1 - δ₁) + (1 - ε₁) * R₂ -
              (ε₁ * R₂ / (1 - δ₁ * δ₂)) * (1 - δ₁ - δ₂ + δ₁ * δ₂) := by ring
          have hrhs : (1 - ε₂) * R₁ * ((1 - δ₂) / (1 - δ₁)) +
              ε₂ * R₁ * δ₁ * (1 - δ₂) * (1 / (1 - δ₁) - δ₂ / (1 - δ₁ * δ₂)) =
              (1 - ε₂) * R₁ * ((1 - δ₂) / (1 - δ₁)) +
              (δ₁ * ε₂ * R₁ * ((1 - δ₂) / (1 - δ₁)) -
                δ₁ * ε₂ * R₁ * (δ₂ * ((1 - δ₂) / (1 - δ₁ * δ₂)))) := by ring
          linarith only [hsub, hlhs, hrhs]
        have hslack_ge : S_super ≤
            (α₃ * (1 - δ₂) + α₄low * (1 - δ₂) - (1 - 2 * t) * B) -
              (α₂ * ((1 - δ₁) * δ₂) + r₂ * (1 - ε₁)) := by
          have h1 : α₃ * (1 - δ₂) = (1 - 2 * t + η) * C := by dsimp [α₃, C]; ring
          have h2 : α₄low * (1 - δ₂) = (1 - 2 * t - η) * A := by dsimp [α₄low, A]; ring
          have h3 : α₂ * ((1 - δ₁) * δ₂) + r₂ * (1 - ε₁) ≤
              (1 - 3 * t) * ((ε₁ * R₂ / (1 - δ₁ * δ₂)) * ((1 - δ₁) * δ₂) + (1 - ε₁) * R₂) := by
            dsimp [α₂, r₂]
            have : 0 ≤ (1 - ε₁) * R₂ := mul_nonneg (sub_nonneg.mpr hε₁1) hR₂_nn
            nlinarith only [this, ht_pos]
          rw [hbal_id] at h3
          have h4 : (t * (A - B) - η * A) ≥ (3 / 4 : ℝ) * (1 - δ₂) * t * A := by
            dsimp [η]; nlinarith only [hAB_ge, ht_pos]
          have h5 : (1 - 2 * t + η) * C + (1 - 2 * t - η) * A - (1 - 2 * t) * B -
              (1 - 3 * t) * (C + (A - B)) =
              (t + η) * C + (t * (A - B) - η * A) := by ring
          dsimp [S_super]
          linarith only [h1, h2, h3, h4, h5]
        have hγn_sup : 12 * γ * (n : ℝ) ≤ S_super * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_sup hn_pos.le
        have hunc_app : (uncachedBitCount (Fin.append
            (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) (fun ℓ ↦ !g.e₁ ℓ)) : ℝ) =
            (uncachedBitCount (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) +
              (cachedBitCount g.e₁ : ℝ) := by
          rw [uncachedBitCount_fin_append, Nat.cast_add]
          congr 1; congr 1
          simp [uncachedBitCount_def, cachedBitCount_def]
        have hreal : (uncachedBitCount (Fin.append
            (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) (fun ℓ ↦ !g.e₁ ℓ)) : ℝ) + (d n : ℝ) ≤
            (cachedBitCount (fun u₃ ↦ g.s₂ (eIII u₃)) : ℝ) +
              (cachedBitCount (arqAlignedActive
                (fun u₄ ↦ g.s₁ (eIV u₄)) (fun u₄ ↦ g.s₂ (eIV u₄))
                (fun j ↦ g.s₂ (eI (caseCFalseEmb (fun u₁ ↦ g.s₁ (eI u₁)) j)))) : ℝ) := by
          rw [hunc_app]
          have hT₂_mul : (T₂ n : ℝ) * ((1 - δ₁) * δ₂) ≤ α₂ * (n : ℝ) * ((1 - δ₁) * δ₂) :=
            mul_le_mul_of_nonneg_right hT₂_le (mul_nonneg h1_δ₁.le hδ₂0)
          have hm₂_mul : (m₂ n : ℝ) * (1 - ε₁) ≤ r₂ * (n : ℝ) * (1 - ε₁) :=
            mul_le_mul_of_nonneg_right hm₂_le (sub_nonneg.mpr hε₁1)
          have hT₃_mul : (α₃ * (n : ℝ) - 1) * (1 - δ₂) ≤ (T₃ n : ℝ) * (1 - δ₂) :=
            mul_le_mul_of_nonneg_right hT₃_ge h1_δ₂.le
          have hp4' : (cachedBitCount g.e₁ : ℝ) ≤ (m₂ n : ℝ) * (1 - ε₁) + γ * (n : ℝ) := hp4
          have hp7' : (uncachedBitCount (fun u₂ ↦ !g.s₁ (eII u₂) || g.s₂ (eII u₂)) : ℝ) ≤
              (T₂ n : ℝ) * ((1 - δ₁) * δ₂) + γ * (n : ℝ) := hp7
          have hp9' : (T₃ n : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
              (cachedBitCount (fun u₃ ↦ g.s₂ (eIII u₃)) : ℝ) := hp9
          have hmul_sl : S_super * (n : ℝ) ≤
              ((α₃ * (1 - δ₂) + α₄low * (1 - δ₂) - (1 - 2 * t) * B) -
                (α₂ * ((1 - δ₁) * δ₂) + r₂ * (1 - ε₁))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hslack_ge hn_pos.le
          linarith only [hphase4_lb, hγn_sup, hmul_sl, hT₂_mul, hm₂_mul, hT₃_mul,
            hp4', hp7', hp9', hd_le, h4_le_γn, hδ₂0]
        exact_mod_cast hreal
      exact dnCaseC_ensemble_error_le (hT_le n) w₁ w₂ g harq hA1 hA3 hH2 hG34
    · exact caseC_good_tail_bound (hT_le n) hm₁_le_n hm₂_le_n
        hT₁_le_n hT₂_le_n hT₃_le_n hT₄_le_n hT₄low_le_T₄ hn1
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 hγ_pos
  let θsel (n : ℕ) : CaseCCodebook (T₁ n) (T₂ n) (T₃ n) (T₄ n) (m₁ n) (m₂ n) :=
    if hn : N₀ ≤ n then Classical.choose (hex n hn) else (0, 0, 0, 0, 0)
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ d n + 2 * ((5 / γ ^ 2) / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa [d] using ((tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_pow_half_floor_atTop hγ_pos)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_const_div_nat_atTop (5 / γ ^ 2)))
  refine ⟨m₁, m₂,
    fun n ↦ dnCaseCEnc (hT_le n) (θsel n).1 (θsel n).2.1 (θsel n).2.2.1 (θsel n).2.2.2.1
      (θsel n).2.2.2.2,
    fun n ↦ dnCaseCDec (hT_le n) (θsel n).1 (θsel n).2.1 (θsel n).2.2.1 (θsel n).2.2.2.1
      (θsel n).2.2.2.2,
    tendsto_floor_mul_div_atTop hr₁0, tendsto_floor_mul_div_atTop hr₂0, ?_, ?_⟩
  · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx1AvgErrorProb_nonneg _ _
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
      (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
        simpa [θsel, hn] using (Classical.choose_spec (hex n hn)).1⟩) herr_lim
  · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx2AvgErrorProb_nonneg _ _
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
      (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
        simpa [θsel, hn] using (Classical.choose_spec (hex n hn)).2⟩) herr_lim

/-- **Operational achievability of the full delayed-CSIT capacity region under one-sided
non-blind delayed CSIT** (`operationalCapacityOneSidedDelayedCSITNonBlind`,
`\label{THM:Capacity_Out_BIC_Delayed}` and Section V.C). -/
theorem delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITNonBlind
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  have hsub := (operationalCapacityNoCSITBlind_subset_oneSidedBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).trans <|
    (operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
  exact delayedCSITOuterRegion_subset_of_convex
    (convex_operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    (hsub (zero_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1))
    (hsub (bec_rx1_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1))
    (hsub (bec_rx2_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1))
    (fun hprod ↦ delayedCSITCorner_mem_operationalCapacityOneSidedDelayedCSITNonBlind
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 hprod)

/-- **Operational achievability of the full delayed-CSIT capacity region under global non-blind
delayed CSIT** (`operationalCapacityDelayedCSITNonBlind`). -/
theorem delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITNonBlind
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 :=
  (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITNonBlind
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)

end CaseCAchievability

end Papers.arxiv_2105_00323

end
