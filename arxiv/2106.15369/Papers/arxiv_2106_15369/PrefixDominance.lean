module

/-
Source paper attribution (adapted work):
Title: Isotonic regression for functionals of elicitation complexity greater than one
Authors: Anja Mühlemann, Johanna F. Ziegel
Copyright © 2021 Anja Mühlemann, Johanna F. Ziegel.
Source: https://arxiv.org/abs/2106.15369 (arXiv:2106.15369v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: This Lean 4 formalization is an AI-generated derivative adapted from the
  source preprint above. Pursuant to CC BY 4.0 §5, the source work is provided as-is without
  warranty of any kind, and no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2106_15369.OrderSensitivity
public import Papers.arxiv_2106_15369.TotalOrder

/-!
# Prefix/Suffix Dominance and Minimal Extremal Solutions (Section 3.2)

This module completes Section 3.2 of Mühlemann and Ziegel
(`arXiv:2106.15369v1`):

* `prop_main_weighted`, `prop_main_prefix`, and `prop_main_suffix`: Proposition 3.7, proving
  weighted objective dominance of `gHat₁⁻` for fixed `g₂` and
  prefix/suffix mixture-loss inequalities between any optimal isotonic solution `gHat₁` and
  `gHat₁⁻`.
* `prop_minimizers`: Proposition 3.8, showing that whenever a global
  minimizer `(gHat₁, gHat₂)` of the bivariate isotonic objective exists, the extremal pair
  `(gHat₁⁻(·; h(gHat₂)), gHat₂⁻(·; gHat₁⁻(·; h(gHat₂))))` is also a global minimizer.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

private lemma tailScore_eq {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) (U : Finset ι) :
    tailScore V w y η U = ∑ i ∈ U, w i * V η (y i) := rfl

private lemma geFinset_mem_inducedUpperSets_pd {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {g : ι → ℝ} (hg : g ∈ isotoneCone x) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hg hij))

private lemma integrable_finset_sum_pd {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun η ↦ ∑ i ∈ S, f i η) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun η ↦ ∑ i ∈ insert a s, f i η) = fun η ↦ f a η + ∑ i ∈ s, f i η := by
      ext η; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `Fin k` version of Lemma 3.3: restricting `z` from `Fin k₂` to
`Fin k₁` (`k₁ ≤ k₂`) can only increase `isotoneIdLower`. -/
private lemma lem_order_fin {k₁ k₂ : ℕ} {X : Type*} [Preorder X] {z : Fin k₂ → X}
    (hz : StrictMono z) (V : ℝ → ℝ → ℝ) (w y : Fin k₂ → ℝ) (hk : k₁ ≤ k₂) (j : Fin k₁) :
    isotoneIdLower z V w y (Fin.castLE hk j) ≤
      isotoneIdLower (fun i : Fin k₁ ↦ z (Fin.castLE hk i)) V
        (fun i : Fin k₁ ↦ w (Fin.castLE hk i)) (fun i : Fin k₁ ↦ y (Fin.castLE hk i)) j := by
  let emb : Fin k₁ ↪ Fin k₂ := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  rw [isotoneIdLower_def, isotoneIdLower_def, Finset.sup'_le_iff]
  intro U hU
  obtain ⟨hU_up, hjU⟩ := mem_upperSetsContaining_iff.mp hU
  let U' : Finset (Fin k₁) := Finset.univ.filter fun a : Fin k₁ ↦ emb a ∈ U
  have hU'_cont : U' ∈ upperSetsContaining (fun i : Fin k₁ ↦ z (Fin.castLE hk i)) j := by
    rw [mem_upperSetsContaining_iff]
    refine ⟨mem_inducedUpperSets_iff.mpr fun a b ha hab ↦ ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjU⟩⟩
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ b, (mem_inducedUpperSets_iff.mp hU_up) ha.2 hab⟩
  refine le_trans ?_
    (Finset.le_sup' (f := fun U₀ ↦
      (lowerSetsContaining (fun i : Fin k₁ ↦ z (Fin.castLE hk i)) j).inf'
        (lowerSetsContaining_nonempty _ j) fun L₀ ↦
          idFunctionalLower V (fun i : Fin k₁ ↦ w (Fin.castLE hk i))
            (fun i : Fin k₁ ↦ y (Fin.castLE hk i)) (U₀ ∩ L₀)) hU'_cont)
  rw [Finset.le_inf'_iff]
  intro L' hL'
  obtain ⟨hL'_low, hjL'⟩ := mem_lowerSetsContaining_iff.mp hL'
  let L : Finset (Fin k₂) := L'.map emb
  have hL_cont : L ∈ lowerSetsContaining z (emb j) := by
    rw [mem_lowerSetsContaining_iff]
    refine ⟨mem_inducedLowerSets_iff.mpr fun a b hb hab ↦ ?_,
      Finset.mem_map.mpr ⟨j, hjL', rfl⟩⟩
    obtain ⟨b', hb'_mem, rfl⟩ := Finset.mem_map.mp hb
    have hab' : a ≤ emb b' := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (hz hlt) hab
    have ha_lt : a.1 < k₁ := lt_of_le_of_lt hab' b'.2
    have haL' : (⟨a.1, ha_lt⟩ : Fin k₁) ∈ L' :=
      (mem_inducedLowerSets_iff.mp hL'_low) hb'_mem hab
    exact Finset.mem_map.mpr ⟨⟨a.1, ha_lt⟩, haL', by ext; rfl⟩
  refine le_trans (Finset.inf'_le (f := fun L₀ ↦ idFunctionalLower V w y (U ∩ L₀)) hL_cont) ?_
  have hinter : (U' ∩ L').map emb = U ∩ L := by
    ext k
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      U', L]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨haU, haL'⟩, rfl⟩
      exact ⟨haU, a, haL', rfl⟩
    · rintro ⟨hkU, a, haL', rfl⟩
      exact ⟨a, ⟨hkU, haL'⟩, rfl⟩
  have hsum_eq : ∀ r : ℝ, ∑ i ∈ U ∩ L, w i * V r (y i) =
      ∑ i ∈ U' ∩ L', w (emb i) * V r (y (emb i)) := by
    intro r
    rw [← hinter, Finset.sum_map]
  simp only [idFunctionalLower_def, hsum_eq]
  exact le_rfl

/-- `Fin (k + 1)` version of Corollary 3.5. -/
private lemma cor_opt_fin {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y gHat₁ : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    {k : ℕ} (hk : k + 1 < n) (hjump : gHat₁ ⟨k, Nat.lt_of_succ_lt hk⟩ < gHat₁ ⟨k + 1, hk⟩) :
    IsMinOn
      (fun g' : Fin (k + 1) → ℝ ↦
        ∑ j : Fin (k + 1), w (Fin.castLE (Nat.le_of_lt hk) j) *
          mixtureIdLoss V H₁ (g' j) (y (Fin.castLE (Nat.le_of_lt hk) j)))
      (isotoneCone (fun i : Fin (k + 1) ↦ z (Fin.castLE (Nat.le_of_lt hk) i)))
      (fun i : Fin (k + 1) ↦ gHat₁ (Fin.castLE (Nat.le_of_lt hk) i)) := by
  have hopt := cor_opt hz hV hH₁ hw hbracket hgHat₁ hmin (m := k) hk hjump
  let e : Fin (k + 1) ≃ {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ} :=
    { toFun := fun i ↦ ⟨Fin.castLE (Nat.le_of_lt hk) i, by
        rw [suffixFinset_compl, mem_prefixFinset_iff]; exact i.2⟩
      invFun := fun b ↦ ⟨b.1.1, by
        have hb : b.1 ∈ prefixFinset n (k + 1) := (suffixFinset_compl n (k + 1)) ▸ b.2
        rw [mem_prefixFinset_iff] at hb; exact hb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  intro g' hg'
  change (∑ j : Fin (k + 1), _) ≤ ∑ j : Fin (k + 1), _
  have hg'_e : (fun b : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ} ↦ g' (e.symm b)) ∈
      isotoneCone (fun b : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ} ↦ z b.1) :=
    fun a b hab ↦ hg' hab
  have hle := hopt hg'_e
  change (∑ b : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ}, _) ≤
    ∑ b : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ}, _ at hle
  have hbij : ∀ f : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ} → ℝ,
      (∑ b : {b : Fin n // b ∈ (suffixFinset n (k + 1))ᶜ}, f b) =
        ∑ j : Fin (k + 1), f (e j) := by
    intro f
    refine (Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
      (fun (j : Fin (k + 1)) _ ↦ e j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun b _ ↦ ⟨e.symm b, Finset.mem_univ _, Equiv.apply_symm_apply e b⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij (fun b ↦ w b.1 * mixtureIdLoss V H₁ (gHat₁ b.1) (y b.1)),
    hbij (fun b ↦ w b.1 * mixtureIdLoss V H₁ (g' (e.symm b)) (y b.1))] at hle
  exact hle

/-- If `gHat₁` is optimal on `Fin n` and dominates `isotoneIdLower` on `Fin k` (`k ≤ n`), then
`gHat₁|_{Fin k}` is optimal on `Fin k`. -/
private lemma fin_isMinOn_of_all_ge_isotoneIdLower {n : ℕ} {X : Type*} [Preorder X]
    {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {w y gHat₁ : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    {k : ℕ} (hk : k ≤ n)
    (hge : ∀ j : Fin k,
      isotoneIdLower (fun i : Fin k ↦ z (Fin.castLE hk i)) V
        (fun i : Fin k ↦ w (Fin.castLE hk i)) (fun i : Fin k ↦ y (Fin.castLE hk i)) j ≤
        gHat₁ (Fin.castLE hk j)) :
    IsMinOn
      (fun g' : Fin k → ℝ ↦
        ∑ j : Fin k, w (Fin.castLE hk j) * mixtureIdLoss V H₁ (g' j) (y (Fin.castLE hk j)))
      (isotoneCone (fun i : Fin k ↦ z (Fin.castLE hk i)))
      (fun i : Fin k ↦ gHat₁ (Fin.castLE hk i)) := by
  let emb : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  intro g' hg'
  change (∑ j : Fin k, w (emb j) * mixtureIdLoss V H₁ (gHat₁ (emb j)) (y (emb j))) ≤
    ∑ j : Fin k, w (emb j) * mixtureIdLoss V H₁ (g' j) (y (emb j))
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
      (fun i : Fin k ↦ w (emb i)) (fun i : Fin k ↦ y (emb i))
      (fun i : Fin k ↦ gHat₁ (emb i)) g']
  have hae_min : ∀ᵐ η ∂H₁, ∀ U ∈ inducedUpperSets z,
      tailScore V w y η (geFinset gHat₁ η) ≤ tailScore V w y η U := by
    let mHat := isotoneIdLower z V w y
    have hm_min := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hgHat₁
    have hg_min := hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket)
    have heq_sum :
        (∑ i, w i * mixtureIdLoss V H₁ (mHat i) (y i)) =
          ∑ i, w i * mixtureIdLoss V H₁ (gHat₁ i) (y i) := le_antisymm hm_min hg_min
    let diff : ℝ → ℝ := fun η ↦
      tailScore V w y η (geFinset gHat₁ η) - tailScore V w y η (geFinset mHat η)
    have hdiff_int : Integrable diff H₁ := by
      have hint := integrable_finset_sum_pd Finset.univ
        (fun i η ↦ w i * (elemIdScore V η (gHat₁ i) (y i) - elemIdScore V η (mHat i) (y i))) H₁
        fun i _ ↦ ((integrable_elemIdScore hV.monotone H₁ (gHat₁ i) (y i)).sub
          (integrable_elemIdScore hV.monotone H₁ (mHat i) (y i))).const_mul (w i)
      refine hint.congr (ae_of_all _ fun η ↦ ?_)
      simp only [diff, tailScore_eq, geFinset_def, Finset.sum_filter, elemIdScore_sub_elemIdScore]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_int_eq : ∫ η, diff η ∂H₁ = 0 := by
      have hsum :
          (∑ i, (w i * mixtureIdLoss V H₁ (gHat₁ i) (y i) -
            w i * mixtureIdLoss V H₁ (mHat i) (y i))) = ∫ η, diff η ∂H₁ := by
        rw [sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ w y gHat₁ mHat]
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        simp only [diff, tailScore_eq, geFinset_def, Finset.sum_filter]
      rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
    have hdiff_nonneg : 0 ≤ᵐ[H₁] diff := ae_of_all _ fun η ↦ by
      dsimp only [diff, Pi.zero_apply]
      linarith [geFinset_isotoneIdLower_isMin_tailScore hV hw hbracket η (geFinset gHat₁ η)
        (geFinset_mem_inducedUpperSets_pd hgHat₁ η)]
    have hae_zero : diff =ᵐ[H₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp h_int_eq
    filter_upwards [hae_zero] with η hη U hU
    have h0 : tailScore V w y η (geFinset gHat₁ η) = tailScore V w y η (geFinset mHat η) :=
      sub_eq_zero.mp hη
    rw [h0]
    exact geFinset_isotoneIdLower_isMin_tailScore hV hw hbracket η U hU
  refine integral_nonpos_of_ae ?_
  filter_upwards [hae_min] with η hη_min
  have hsub_eq : (Finset.univ.filter fun i : Fin k ↦ η ≤ gHat₁ (emb i)) =
      geFinset (fun i : Fin k ↦ gHat₁ (emb i)) η := rfl
  have hg'_eq : (Finset.univ.filter fun i : Fin k ↦ η ≤ g' i) = geFinset g' η := rfl
  rw [hsub_eq, hg'_eq]
  dsimp only [Pi.zero_apply]
  rw [sub_nonpos]
  let U₀ : Finset (Fin n) := suffixFinset n k
  have hU₀ : U₀ ∈ inducedUpperSets z := suffixFinset_mem_inducedUpperSets hz k
  by_cases hU₀_sub : U₀ ⊆ geFinset gHat₁ η
  · let e : Fin k ≃ {b : Fin n // b ∈ (suffixFinset n k)ᶜ} :=
      { toFun := fun i ↦ ⟨emb i, by
          rw [suffixFinset_compl, mem_prefixFinset_iff]; exact i.2⟩
        invFun := fun b ↦ ⟨b.1.1, by
          have hb : b.1 ∈ prefixFinset n k := (suffixFinset_compl n k) ▸ b.2
          rw [mem_prefixFinset_iff] at hb; exact hb⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hU'_up :
        (geFinset g' η).map e.toEmbedding ∈
          inducedUpperSets (fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦ z b.1) := by
      rw [mem_inducedUpperSets_iff]
      intro a b ha hab
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
      refine Finset.mem_map.mpr ⟨e.symm b, ?_, Equiv.apply_symm_apply e b⟩
      exact (mem_inducedUpperSets_iff.mp (geFinset_mem_inducedUpperSets_pd hg' η)) ha₀ hab
    have hres := lem_index_upperSet hU₀ V w y η hη_min hU₀_sub
      ((geFinset g' η).map e.toEmbedding) hU'_up
    have hmap_lhs : (geFinset (fun i : Fin k ↦ gHat₁ (emb i)) η).map e.toEmbedding =
        Finset.univ.filter fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦
          b.1 ∈ geFinset gHat₁ η := by
      ext b
      simp only [Finset.mem_map, mem_geFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hb; exact ⟨e.symm b, hb, Equiv.apply_symm_apply e b⟩
    have hlhs_eq :
        tailScore V (fun i : Fin k ↦ w (emb i)) (fun i : Fin k ↦ y (emb i)) η
          (geFinset (fun i : Fin k ↦ gHat₁ (emb i)) η) =
        tailScore V (fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦ w b.1)
          (fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦ y b.1) η
          (Finset.univ.filter fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦
            b.1 ∈ geFinset gHat₁ η) := by
      rw [← hmap_lhs]; simp only [tailScore_eq, Finset.sum_map]; rfl
    have hrhs_eq :
        tailScore V (fun i : Fin k ↦ w (emb i)) (fun i : Fin k ↦ y (emb i)) η (geFinset g' η) =
        tailScore V (fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦ w b.1)
          (fun b : {b : Fin n // b ∈ (suffixFinset n k)ᶜ} ↦ y b.1) η
          ((geFinset g' η).map e.toEmbedding) := by
      simp only [tailScore_eq, Finset.sum_map]; rfl
    rw [hlhs_eq, hrhs_eq]
    exact hres
  · rw [Finset.not_subset] at hU₀_sub
    obtain ⟨b₀, hb₀_U₀, hb₀_not⟩ := hU₀_sub
    rw [mem_geFinset_iff, not_le] at hb₀_not
    rw [mem_suffixFinset_iff] at hb₀_U₀
    have hB_empty : geFinset (fun i : Fin k ↦ gHat₁ (emb i)) η = ∅ := by
      ext a
      simp only [mem_geFinset_iff, Finset.notMem_empty, iff_false, not_le]
      have hle_fin : emb a ≤ b₀ := Fin.le_def.mpr (le_trans (Nat.le_of_lt a.2) hb₀_U₀)
      exact lt_of_le_of_lt (hgHat₁ (hz.monotone hle_fin)) hb₀_not
    let m_k := isotoneIdLower (fun i : Fin k ↦ z (emb i)) V
      (fun i : Fin k ↦ w (emb i)) (fun i : Fin k ↦ y (emb i))
    have hmk_empty : geFinset m_k η = ∅ := by
      ext a
      simp only [mem_geFinset_iff, Finset.notMem_empty, iff_false, not_le]
      have hle_fin : emb a ≤ b₀ := Fin.le_def.mpr (le_trans (Nat.le_of_lt a.2) hb₀_U₀)
      exact lt_of_le_of_lt (hge a)
        (lt_of_le_of_lt (hgHat₁ (hz.monotone hle_fin)) hb₀_not)
    rw [hB_empty, ← hmk_empty]
    have hbracket_k : ∀ S : Finset (Fin k), S.Nonempty →
        (∃ a, ∑ i ∈ S, w (emb i) * V a (y (emb i)) < 0) ∧
        (∃ b, 0 < ∑ i ∈ S, w (emb i) * V b (y (emb i))) := by
      intro S hS
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbracket (S.map emb) (hS.map (f := emb))
      rw [Finset.sum_map] at ha hb
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact geFinset_isotoneIdLower_isMin_tailScore hV (fun j ↦ hw (emb j)) hbracket_k η
      (geFinset g' η) (geFinset_mem_inducedUpperSets_pd hg' η)

private lemma sum_mul_mixtureIdLoss_le_of_jump_isotoneIdLower {m : ℕ} {X : Type*} [Preorder X]
    {z : Fin m → X} (hz : StrictMono z) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁] {w y g₀ : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin m), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hg₀ : g₀ ∈ isotoneCone z) {j₁ : ℕ} (hj₁_lt : j₁ < m) {c : ℝ}
    (hprev : j₁ = 0 ∨ ∃ h : 0 < j₁, isotoneIdLower z V w y ⟨j₁ - 1, by omega⟩ ≤ c)
    (hcurr : c < isotoneIdLower z V w y ⟨j₁, hj₁_lt⟩)
    (hg₀_le : ∀ a : Fin m, j₁ ≤ a.1 → g₀ a ≤ c) :
    ∑ a ∈ Finset.univ.filter (fun i : Fin m ↦ j₁ ≤ i.1), w a * mixtureIdLoss V H₁ c (y a) ≤
      ∑ a ∈ Finset.univ.filter (fun i : Fin m ↦ j₁ ≤ i.1),
        w a * mixtureIdLoss V H₁ (g₀ a) (y a) := by
  let U_Q : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ j₁ ≤ i.1
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ U_Q w y (fun _ ↦ c) g₀]
  refine integral_nonpos_of_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [sub_nonpos]
  by_cases hηc : η ≤ c
  · have hflt_c : (U_Q.filter fun j ↦ η ≤ c) = U_Q :=
      Finset.filter_true_of_mem fun _ _ ↦ hηc
    rw [hflt_c]
    let S := U_Q.filter fun j ↦ η ≤ g₀ j
    have hSQ : S ⊆ U_Q := Finset.filter_subset _ _
    have hsplit : tailScore V w y η U_Q = tailScore V w y η S + tailScore V w y η (U_Q \ S) := by
      simp only [tailScore_eq]
      rw [Finset.sum_sdiff_eq_sub hSQ]
      ring
    rw [hsplit]
    suffices hnonpos : tailScore V w y η (U_Q \ S) ≤ 0 by linarith
    by_cases hne : (U_Q \ S).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      have hj₀_mem := Finset.mem_sdiff.mp hj₀
      have hj₀_ge : j₁ ≤ j₀.1 := (Finset.mem_filter.mp hj₀_mem.1).2
      obtain ⟨s_max, hs_mem, hs_eq⟩ :=
        Finset.exists_mem_eq_sup' ⟨j₀, hj₀⟩ (fun i : Fin m ↦ i)
      have hs_ge : j₁ ≤ s_max.1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs_mem).1).2
      have hQS_eq : U_Q \ S = Finset.univ.filter fun i : Fin m ↦ j₁ ≤ i.1 ∧ i.1 ≤ s_max.1 := by
        ext k
        rw [Finset.mem_sdiff]
        refine ⟨fun ⟨hk_UQ, hk_notS⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (Finset.mem_filter.mp hk_UQ).2, ?_⟩, fun hk ↦ ?_⟩
        · have hle : k ≤ (U_Q \ S).sup' ⟨j₀, hj₀⟩ (fun i : Fin m ↦ i) :=
            Finset.le_sup' (f := fun i : Fin m ↦ i) (Finset.mem_sdiff.mpr ⟨hk_UQ, hk_notS⟩)
          exact Fin.le_def.mp (hle.trans hs_eq.le)
        · obtain ⟨_, hk_ge, hk_le⟩ := Finset.mem_filter.mp hk
          have hk_UQ : k ∈ U_Q := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ge⟩
          refine ⟨hk_UQ, fun hk_S ↦ ?_⟩
          have hs_lt : g₀ s_max < η :=
            not_le.mp fun hge ↦ (Finset.mem_sdiff.mp hs_mem).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs_mem).1, hge⟩)
          linarith [(Finset.mem_filter.mp hk_S).2, hs_lt,
            hg₀ (hz.monotone (Fin.le_def.mpr hk_le))]
      have hcurr' := hcurr
      rw [isotoneIdLower_def, Finset.lt_sup'_iff] at hcurr'
      obtain ⟨U₁, hU₁_cont, hU₁_gt⟩ := hcurr'
      obtain ⟨hU₁_up, hj₁_U₁⟩ := mem_upperSetsContaining_iff.mp hU₁_cont
      let L_s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 ≤ s_max.1
      have hL_s_cont : L_s ∈ lowerSetsContaining z ⟨j₁, hj₁_lt⟩ := by
        rw [mem_lowerSetsContaining_iff]
        refine ⟨mem_inducedLowerSets_iff.mpr fun a b hb hab ↦ ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ge⟩⟩
        rw [Finset.mem_filter] at hb ⊢
        have hab' : a ≤ b := by
          by_contra hlt'; push Not at hlt'
          exact not_le_of_gt (hz hlt') hab
        exact ⟨Finset.mem_univ a, le_trans hab' hb.2⟩
      have hc_lt_U₁ : c < idFunctionalLower V w y (U₁ ∩ L_s) :=
        lt_of_lt_of_le hU₁_gt (Finset.inf'_le _ hL_s_cont)
      let r : ℝ := (c + idFunctionalLower V w y (U₁ ∩ L_s)) / 2
      have hcr : c < r := by dsimp only [r]; linarith
      have hr_lt : r < idFunctionalLower V w y (U₁ ∩ L_s) := by dsimp only [r]; linarith
      have hU₁L_ne : (U₁ ∩ L_s).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₁_cont hL_s_cont
      obtain ⟨hneg₁, _⟩ := hbracket (U₁ ∩ L_s) hU₁L_ne
      have hsum_U₁L_neg : ∑ i ∈ U₁ ∩ L_s, w i * V r (y i) < 0 :=
        weightedSum_lt_zero_of_lt_idFunctionalLower hV (fun i _ ↦ hw i) hneg₁ hr_lt
      let r₁ : ℕ := U₁.inf' ⟨⟨j₁, hj₁_lt⟩, hj₁_U₁⟩ fun i ↦ i.1
      have hr₁_le : r₁ ≤ j₁ := Finset.inf'_le (f := fun i : Fin m ↦ i.1) hj₁_U₁
      have hU₁_eq : U₁ = Finset.univ.filter fun i : Fin m ↦ r₁ ≤ i.1 := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hk ↦ Finset.inf'_le (f := fun i : Fin m ↦ i.1) hk, fun hk ↦ ?_⟩
        obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
          Finset.exists_mem_eq_inf' ⟨⟨j₁, hj₁_lt⟩, hj₁_U₁⟩ (fun i : Fin m ↦ i.1)
        have hle : i₀ ≤ k := Fin.le_def.mpr (hi₀_eq ▸ hk)
        exact (mem_inducedUpperSets_iff.mp hU₁_up) hi₀_mem (hz.monotone hle)
      have hsum_QS_neg : ∑ i ∈ U_Q ∩ L_s, w i * V r (y i) < 0 := by
        by_cases hr₁_eq : r₁ = j₁
        · have hU₁_UQ : U₁ = U_Q := by
            ext k; simp only [hU₁_eq, U_Q, hr₁_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [← hU₁_UQ]
        · have hr₁_lt_j₁ : r₁ < j₁ := Nat.lt_of_le_of_ne hr₁_le hr₁_eq
          have hj₁_pos : 0 < j₁ := by omega
          obtain ⟨_, hprev_le⟩ := hprev.resolve_left (Nat.ne_of_gt hj₁_pos)
          have hU₁_prev : U₁ ∈ upperSetsContaining z ⟨j₁ - 1, by omega⟩ := by
            rw [mem_upperSetsContaining_iff]
            refine ⟨hU₁_up, ?_⟩
            have hr₁_le_pred : r₁ ≤ j₁ - 1 := by omega
            have hmem : (⟨j₁ - 1, by omega⟩ : Fin m) ∈
                Finset.univ.filter fun i : Fin m ↦ r₁ ≤ i.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁_le_pred⟩
            convert hmem using 1
          have hprev_inf :
              ((lowerSetsContaining z ⟨j₁ - 1, by omega⟩).inf'
                (lowerSetsContaining_nonempty z ⟨j₁ - 1, by omega⟩) fun L₂ ↦
                  idFunctionalLower V w y (U₁ ∩ L₂)) ≤ c := by
            refine le_trans ?_ hprev_le
            rw [isotoneIdLower_def]
            exact Finset.le_sup' (fun U' ↦ (lowerSetsContaining z ⟨j₁ - 1, by omega⟩).inf'
              (lowerSetsContaining_nonempty z ⟨j₁ - 1, by omega⟩) fun L₂ ↦
                idFunctionalLower V w y (U' ∩ L₂)) hU₁_prev
          obtain ⟨L₂, hL₂_cont, hL₂_eq⟩ := Finset.exists_mem_eq_inf'
            (lowerSetsContaining_nonempty z ⟨j₁ - 1, by omega⟩)
            (fun L₂ ↦ idFunctionalLower V w y (U₁ ∩ L₂))
          rw [hL₂_eq] at hprev_inf
          obtain ⟨hL₂_low, hj₁_L₂⟩ := mem_lowerSetsContaining_iff.mp hL₂_cont
          let s₂ : ℕ := L₂.sup' ⟨⟨j₁ - 1, by omega⟩, hj₁_L₂⟩ fun i ↦ i.1
          have hs₂_ge : j₁ - 1 ≤ s₂ := Finset.le_sup' (f := fun i : Fin m ↦ i.1) hj₁_L₂
          have hL₂_eq_flt : L₂ = Finset.univ.filter fun i : Fin m ↦ i.1 ≤ s₂ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hk ↦ Finset.le_sup' (f := fun i : Fin m ↦ i.1) hk, fun hk ↦ ?_⟩
            obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
              Finset.exists_mem_eq_sup' ⟨⟨j₁ - 1, by omega⟩, hj₁_L₂⟩ (fun i : Fin m ↦ i.1)
            have hle : k ≤ i₀ := Fin.le_def.mpr (hi₀_eq ▸ hk)
            exact (mem_inducedLowerSets_iff.mp hL₂_low) hi₀_mem (hz.monotone hle)
          have hs₂_lt_j₁ : s₂ < j₁ := by
            by_contra hge; push Not at hge
            have hL₂_j₁ : L₂ ∈ lowerSetsContaining z ⟨j₁, hj₁_lt⟩ := by
              rw [mem_lowerSetsContaining_iff]
              refine ⟨hL₂_low, ?_⟩
              rw [hL₂_eq_flt, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hge⟩
            have hc_lt := lt_of_lt_of_le hU₁_gt (Finset.inf'_le _ hL₂_j₁)
            linarith
          have hs₂_eq : s₂ = j₁ - 1 := by omega
          have hpart : U₁ ∩ L_s = (U₁ ∩ L₂) ∪ (U_Q ∩ L_s) := by
            ext k
            simp only [hU₁_eq, hL₂_eq_flt, hs₂_eq, U_Q, L_s, Finset.mem_inter, Finset.mem_union,
              Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hdisj : Disjoint (U₁ ∩ L₂) (U_Q ∩ L_s) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [hL₂_eq_flt, hs₂_eq, U_Q, Finset.mem_inter, Finset.mem_filter,
              Finset.mem_univ, true_and] at hk1 hk2
            omega
          have hU₁L₂_ne : (U₁ ∩ L₂).Nonempty :=
            inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₁_prev hL₂_cont
          obtain ⟨_, hpos₂⟩ := hbracket (U₁ ∩ L₂) hU₁L₂_ne
          have hnonneg₂ : 0 ≤ ∑ i ∈ U₁ ∩ L₂, w i * V r (y i) := by
            by_contra hlt₂; push Not at hlt₂
            have hle_id :=
              le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ hw i) hpos₂ hlt₂
            linarith
          rw [hpart, Finset.sum_union hdisj] at hsum_U₁L_neg
          linarith
      have hQS_inter_eq : U_Q ∩ L_s = U_Q \ S := by
        ext k
        simp only [hQS_eq, U_Q, L_s, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hQS_inter_eq] at hsum_QS_neg
      have hmono := hV.weightedSum_monotone (y := y) (S := U_Q \ S) (fun i _ ↦ hw i)
        (le_trans hηc hcr.le)
      simp only [tailScore_eq]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, tailScore_eq]
  · have hflt_c : (U_Q.filter fun j ↦ η ≤ c) = ∅ := by
      ext k; simp [hηc]
    have hflt_g : (U_Q.filter fun j ↦ η ≤ g₀ j) = ∅ := by
      ext k
      simp only [U_Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_le]
      intro hk_ge
      exact lt_of_le_of_lt (hg₀_le k hk_ge) (not_le.mp hηc)
    simp [hflt_c, hflt_g, tailScore_eq]

/-- **Proposition 3.7 (Weighted Objective Dominance)**: For fixed `g₂` with
weights `w_i = h(g₂(z_i)) ≥ 0`, `gHat₁⁻ = isotoneIdLower z V w y` achieves the minimum of
`g₁ ↦ isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y` over all `g₁ ∈ isotoneCone z`. -/
theorem prop_main_weighted {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {h : ℝ → ℝ} (g₂ y : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ h (g₂ i))
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i)))
    {g₁ : Fin n → ℝ} (hg₁ : g₁ ∈ isotoneCone z) :
    isoBregmanObj (mixtureIdLoss V H₁) h (isotoneIdLower z V (fun i ↦ h (g₂ i)) y) g₂ y ≤
      isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y :=
  (prop_fixgi_isotone z hV g₂ y hw hbracket).2.1 hg₁

/-- **Proposition 3.7 (Prefix Inequality, eq. `(eq:wts1)`)**: For strictly
ordered covariates `z_1 < ⋯ < z_n`, an optimal weighted isotonic solution `gHat₁ ∈ isotoneCone z`,
and any `m ≤ n`, `gHat₁` has weighted loss no greater than `gHat₁⁻` on the prefix
`{z_1, ..., z_m}`. -/
theorem prop_main_prefix {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y gHat₁ : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    (m : ℕ) :
    ∑ ℓ ∈ prefixFinset n m, w ℓ * mixtureIdLoss V H₁ (gHat₁ ℓ) (y ℓ) ≤
      ∑ ℓ ∈ prefixFinset n m, w ℓ * mixtureIdLoss V H₁ (isotoneIdLower z V w y ℓ) (y ℓ) := by
  let mHat := isotoneIdLower z V w y
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : prefixFinset n 0 = ∅ := by
      ext i; simp [mem_prefixFinset_iff]
    simp [hempty]
  by_cases hmn : n ≤ m
  · have huniv : prefixFinset n m = Finset.univ := by
      ext i; simp [mem_prefixFinset_iff, Nat.lt_of_lt_of_le i.2 hmn]
    rw [huniv]
    exact hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket)
  push Not at hmn
  have hm_le : m ≤ n := Nat.le_of_lt hmn
  let emb_m : Fin m ↪ Fin n := ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
  have hsum_pre : ∀ f : Fin n → ℝ,
      ∑ ℓ ∈ prefixFinset n m, f ℓ = ∑ i : Fin m, f (emb_m i) := by
    intro f
    have hmap : (Finset.univ : Finset (Fin m)).map emb_m = prefixFinset n m := by
      ext k
      simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_prefixFinset_iff, emb_m,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hk ↦ ⟨⟨k.1, hk⟩, by ext; rfl⟩⟩
    rw [← hmap, Finset.sum_map]
  rw [hsum_pre, hsum_pre]
  let m_m : Fin m → ℝ := isotoneIdLower (fun i : Fin m ↦ z (emb_m i)) V
    (fun i : Fin m ↦ w (emb_m i)) (fun i : Fin m ↦ y (emb_m i))
  have hbracket_m : ∀ S : Finset (Fin m), S.Nonempty →
      (∃ a, ∑ i ∈ S, w (emb_m i) * V a (y (emb_m i)) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, w (emb_m i) * V b (y (emb_m i))) := by
    intro S hS
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbracket (S.map emb_m) (hS.map (f := emb_m))
    rw [Finset.sum_map] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hmHat_le_gHat₁ : ∀ i : Fin n, mHat i ≤ gHat₁ i := fun i ↦
    isotoneIdLower_le_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin i
  by_cases hall_ge : ∀ j : Fin m, m_m j ≤ gHat₁ (emb_m j)
  · have hmin_m := fin_isMinOn_of_all_ge_isotoneIdLower hz hV hw hbracket hgHat₁ hmin hm_le hall_ge
    have hmHat_cone : (fun i : Fin m ↦ mHat (emb_m i)) ∈
        isotoneCone (fun i : Fin m ↦ z (emb_m i)) :=
      fun _ _ hab ↦ isotoneIdLower_mem_isotoneCone hV hw hbracket hab
    exact hmin_m hmHat_cone
  · push Not at hall_ge
    let jumps := Finset.univ.filter fun k : Fin (m - 1) ↦
      gHat₁ ⟨k.1, by omega⟩ < gHat₁ ⟨k.1 + 1, by omega⟩
    let k_start : ℕ := if hJ : jumps.Nonempty then (jumps.sup' hJ fun k ↦ k.1) + 1 else 0
    have hk_le_m : k_start < m := by
      dsimp only [k_start]
      split_ifs with hJ
      · have hlt : (jumps.sup' hJ fun k ↦ k.1) < m - 1 :=
          (Finset.sup'_lt_iff hJ).mpr fun k _ ↦ k.2
        omega
      · omega
    have hg_const : ∀ ℓ : Fin n, k_start ≤ ℓ.1 → ℓ.1 < m →
        gHat₁ ℓ = gHat₁ ⟨k_start, by omega⟩ := by
      intro ℓ hlo hhi
      have hno_step : ∀ (t : ℕ) (ht2 : t + 1 < m), k_start ≤ t →
          gHat₁ ⟨t, by omega⟩ = gHat₁ ⟨t + 1, by omega⟩ := by
        intro t ht2 ht1
        have hle : gHat₁ ⟨t, by omega⟩ ≤ gHat₁ ⟨t + 1, by omega⟩ :=
          hgHat₁ (hz.monotone (Fin.le_def.mpr (Nat.le_succ t)))
        refine le_antisymm hle ?_
        by_contra hlt; push Not at hlt
        have ht_mem : (⟨t, by omega⟩ : Fin (m - 1)) ∈ jumps :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hJ : jumps.Nonempty := ⟨⟨t, by omega⟩, ht_mem⟩
        have hsup_ge : t ≤ jumps.sup' hJ (fun k ↦ k.1) :=
          Finset.le_sup' (f := fun k : Fin (m - 1) ↦ k.1) ht_mem
        dsimp only [k_start] at ht1
        simp only [hJ, ↓reduceDIte] at ht1
        omega
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hlo
      have h_ind : ∀ (d' : ℕ) (hd_lt : k_start + d' < m),
          gHat₁ ⟨k_start + d', by omega⟩ = gHat₁ ⟨k_start, by omega⟩ := by
        intro d'
        induction d' with
        | zero => intro _; rfl
        | succ d' ih =>
          intro hd_lt
          have hprev_eq := ih (by omega)
          have hstep := hno_step (k_start + d') (by omega) (Nat.le_add_right k_start d')
          have hfin_s : (⟨k_start + (d' + 1), by omega⟩ : Fin n) =
              ⟨k_start + d' + 1, by omega⟩ := by ext; dsimp only; omega
          rw [hfin_s, ← hstep, hprev_eq]
      have hfin : ℓ = ⟨k_start + d, by omega⟩ := by ext; omega
      rw [hfin]
      exact h_ind d (hd_eq ▸ hhi)
    have hpre_kstart_le : ∀ ℓ : Fin m, ℓ.1 < k_start → m_m ℓ ≤ gHat₁ (emb_m ℓ) := by
      intro ℓ hℓ
      dsimp only [k_start] at hℓ
      split_ifs at hℓ with hJ
      · set k_last := jumps.sup' hJ fun k ↦ k.1
        have hk_lt : k_last < m - 1 := (Finset.sup'_lt_iff hJ).mpr fun k _ ↦ k.2
        have hk_jump : gHat₁ ⟨k_last, by omega⟩ < gHat₁ ⟨k_last + 1, by omega⟩ := by
          by_contra hle; push Not at hle
          have h_all_lt : ∀ k ∈ jumps, k.1 < k_last := by
            intro k hk
            refine lt_of_le_of_ne (Finset.le_sup' (f := fun j : Fin (m - 1) ↦ j.1) hk) ?_
            intro heq
            have hkj := (Finset.mem_filter.mp hk).2
            have h1 : (⟨k.1, by omega⟩ : Fin n) = ⟨k_last, by omega⟩ := by ext; exact heq
            have h2 : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨k_last + 1, by omega⟩ := by
              ext; dsimp only; omega
            rw [h1, h2] at hkj
            exact not_lt_of_ge hle hkj
          exact lt_irrefl k_last ((Finset.sup'_lt_iff hJ).mpr h_all_lt)
        have hopt_k := cor_opt_fin hz hV hH₁ hw hbracket hgHat₁ hmin
          (k := k_last) (by omega) hk_jump
        have h1 := lem_order_fin (z := fun i : Fin m ↦ z (emb_m i))
          (fun _ _ hab ↦ hz hab) V (fun i : Fin m ↦ w (emb_m i))
          (fun i : Fin m ↦ y (emb_m i)) (by omega : k_last + 1 ≤ m) ⟨ℓ.1, hℓ⟩
        have h2 := isotoneIdLower_le_of_isMinOn hV hH₁
          (fun i : Fin (k_last + 1) ↦ hw (Fin.castLE (by omega) i))
          (fun S hS ↦ by
            let emb_k : Fin (k_last + 1) ↪ Fin n :=
              ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
            obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbracket (S.map emb_k) (hS.map (f := emb_k))
            rw [Finset.sum_map] at ha hb
            exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
          (fun _ _ hab ↦ hgHat₁ hab) hopt_k ⟨ℓ.1, hℓ⟩
        exact le_trans h1 h2
      · omega
    set c : ℝ := gHat₁ ⟨k_start, by omega⟩
    have hex_d : ∃ d : ℕ, ∃ hd : k_start + d < m, c < m_m ⟨k_start + d, hd⟩ := by
      obtain ⟨j₀, hj₀⟩ := hall_ge
      have hj₀_ge : k_start ≤ j₀.1 := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (hpre_kstart_le j₀ hlt) hj₀
      refine ⟨j₀.1 - k_start, by omega, ?_⟩
      have hfin_eq : (⟨k_start + (j₀.1 - k_start), by omega⟩ : Fin m) = j₀ := by
        ext; dsimp only; omega
      rw [hfin_eq]
      have hg_eq : gHat₁ (emb_m j₀) = c := hg_const (emb_m j₀) hj₀_ge j₀.2
      linarith
    classical
    let P : ℕ → Prop := fun d ↦ ∃ hd : k_start + d < m, c < m_m ⟨k_start + d, hd⟩
    let d₀ : ℕ := Nat.find hex_d
    obtain ⟨hd₀_m, hd₀_gt⟩ := Nat.find_spec hex_d
    let j₁ : ℕ := k_start + d₀
    have hj₁_lt_m : j₁ < m := hd₀_m
    have hsplit_g := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < j₁)
      (fun i ↦ w (emb_m i) * mixtureIdLoss V H₁ (gHat₁ (emb_m i)) (y (emb_m i)))
    have hsplit_m := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < j₁)
      (fun i ↦ w (emb_m i) * mixtureIdLoss V H₁ (mHat (emb_m i)) (y (emb_m i)))
    have h_first :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j₁),
          w (emb_m i) * mixtureIdLoss V H₁ (gHat₁ (emb_m i)) (y (emb_m i))) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j₁),
          w (emb_m i) * mixtureIdLoss V H₁ (mHat (emb_m i)) (y (emb_m i)) := by
      by_cases hj₁_zero : j₁ = 0
      · have hemp : (Finset.univ.filter fun i : Fin m ↦ i.1 < j₁) = ∅ := by
          ext i; simp [hj₁_zero]
        simp [hemp]
      · have hj₁_le_n : j₁ ≤ n := by omega
        let emb_j₁ : Fin j₁ ↪ Fin n := ⟨Fin.castLE hj₁_le_n, Fin.castLE_injective hj₁_le_n⟩
        have hmap_j₁ : ∀ f : Fin n → ℝ,
            (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j₁), f (emb_m i)) =
              ∑ a : Fin j₁, f (emb_j₁ a) := by
          intro f
          refine (Finset.sum_bij (s := Finset.univ)
            (t := Finset.univ.filter fun i : Fin m ↦ i.1 < j₁)
            (fun (a : Fin j₁) _ ↦ (⟨a.1, by omega⟩ : Fin m))
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, by ext; rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hmap_j₁ (fun i ↦ w i * mixtureIdLoss V H₁ (gHat₁ i) (y i)),
          hmap_j₁ (fun i ↦ w i * mixtureIdLoss V H₁ (mHat i) (y i))]
        have hmin_j₁ := fin_isMinOn_of_all_ge_isotoneIdLower hz hV hw hbracket hgHat₁ hmin
          hj₁_le_n fun a ↦ by
            by_cases hd₀_zero : d₀ = 0
            · have hj₁_eq_ks : j₁ = k_start := by dsimp only [j₁]; omega
              have hJ : jumps.Nonempty := by
                by_contra hemp
                have h0 : k_start = 0 := by dsimp only [k_start]; simp only [hemp, ↓reduceDIte]
                omega
              set k_last := jumps.sup' hJ fun k ↦ k.1
              have hk_lt : k_last < m - 1 := (Finset.sup'_lt_iff hJ).mpr fun k _ ↦ k.2
              have hks_eq : k_start = k_last + 1 := by
                dsimp only [k_start]; simp only [hJ, ↓reduceDIte]; rfl
              have hk_jump : gHat₁ ⟨k_last, by omega⟩ < gHat₁ ⟨k_last + 1, by omega⟩ := by
                by_contra hle; push Not at hle
                have h_all_lt : ∀ k ∈ jumps, k.1 < k_last := by
                  intro k hk
                  refine lt_of_le_of_ne (Finset.le_sup' (f := fun j : Fin (m - 1) ↦ j.1) hk) ?_
                  intro heq
                  have hkj := (Finset.mem_filter.mp hk).2
                  have h1 : (⟨k.1, by omega⟩ : Fin n) = ⟨k_last, by omega⟩ := by ext; exact heq
                  have h2 : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨k_last + 1, by omega⟩ := by
                    ext; dsimp only; omega
                  rw [h1, h2] at hkj
                  exact not_lt_of_ge hle hkj
                exact lt_irrefl k_last ((Finset.sup'_lt_iff hJ).mpr h_all_lt)
              have hopt_k := cor_opt_fin hz hV hH₁ hw hbracket hgHat₁ hmin
                (k := k_last) (by omega) hk_jump
              have h2 := isotoneIdLower_le_of_isMinOn hV hH₁
                (fun i : Fin (k_last + 1) ↦ hw (Fin.castLE (by omega) i))
                (fun S hS ↦ by
                  let emb_k : Fin (k_last + 1) ↪ Fin n :=
                    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
                  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hbracket (S.map emb_k) (hS.map (f := emb_k))
                  rw [Finset.sum_map] at hu hv
                  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩)
                (fun _ _ hab ↦ hgHat₁ hab) hopt_k ⟨a.1, by omega⟩
              have hj₁_klast : j₁ = k_last + 1 := by omega
              have h_congr_klast : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
                  (heq : k₁ = k₂) (i : Fin k₁),
                  isotoneIdLower (fun x : Fin k₁ ↦ z (Fin.castLE hk₁ x)) V
                    (fun x ↦ w (Fin.castLE hk₁ x)) (fun x ↦ y (Fin.castLE hk₁ x)) i ≤
                    gHat₁ (Fin.castLE hk₁ i) ↔
                  isotoneIdLower (fun x : Fin k₂ ↦ z (Fin.castLE hk₂ x)) V
                    (fun x ↦ w (Fin.castLE hk₂ x)) (fun x ↦ y (Fin.castLE hk₂ x))
                    ⟨i.1, heq ▸ i.2⟩ ≤
                    gHat₁ (Fin.castLE hk₂ ⟨i.1, heq ▸ i.2⟩) := by
                rintro k₁ _ hk₁ _ rfl _; exact Iff.rfl
              exact (h_congr_klast j₁ (k_last + 1) hj₁_le_n (by omega) hj₁_klast a).mpr h2
            · have hj₁_pred_lt : j₁ - 1 < m := by omega
              have hprev_le : m_m ⟨j₁ - 1, hj₁_pred_lt⟩ ≤ c := by
                by_contra hgt; push Not at hgt
                have hP : P (d₀ - 1) := ⟨by dsimp only [j₁] at hj₁_lt_m; omega, by
                  have heq : (⟨k_start + (d₀ - 1), by dsimp only [j₁] at hj₁_lt_m; omega⟩ : Fin m) =
                      ⟨j₁ - 1, hj₁_pred_lt⟩ := by ext; dsimp only [j₁]; omega
                  rw [heq]; exact hgt⟩
                exact Nat.find_min hex_d (Nat.sub_lt (Nat.pos_of_ne_zero hd₀_zero) zero_lt_one) hP
              have hm_jump : m_m ⟨j₁ - 1, hj₁_pred_lt⟩ < m_m ⟨j₁, hd₀_m⟩ :=
                lt_of_le_of_lt hprev_le hd₀_gt
              have hm_cone : m_m ∈ isotoneCone (fun i : Fin m ↦ z (emb_m i)) :=
                isotoneIdLower_mem_isotoneCone hV (fun i ↦ hw (emb_m i)) hbracket_m
              have hm_min : IsMinOn
                  (fun g' : Fin m → ℝ ↦
                    ∑ i : Fin m, w (emb_m i) * mixtureIdLoss V H₁ (g' i) (y (emb_m i)))
                  (isotoneCone (fun i : Fin m ↦ z (emb_m i))) m_m :=
                fun g' hg' ↦ sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV
                  (fun i ↦ hw (emb_m i)) hbracket_m hg'
              have hjump_succ :
                  m_m ⟨j₁ - 1, hj₁_pred_lt⟩ < m_m ⟨j₁ - 1 + 1, by omega⟩ := by
                have heq : (⟨j₁ - 1 + 1, by omega⟩ : Fin m) = ⟨j₁, hd₀_m⟩ := by
                  ext; dsimp only; omega
                rw [heq]; exact hm_jump
              have hopt_m := cor_opt_fin (z := fun i : Fin m ↦ z (emb_m i))
                (fun _ _ hab ↦ hz hab) hV hH₁ (fun i ↦ hw (emb_m i)) hbracket_m hm_cone hm_min
                (k := j₁ - 1) (by omega) hjump_succ
              let a' : Fin (j₁ - 1 + 1) := ⟨a.1, by omega⟩
              have hm_le_on_j₁ :
                  isotoneIdLower (fun i : Fin j₁ ↦ z (emb_j₁ i)) V
                    (fun i : Fin j₁ ↦ w (emb_j₁ i)) (fun i : Fin j₁ ↦ y (emb_j₁ i)) a ≤
                  m_m ⟨a.1, by omega⟩ := by
                have h1 := isotoneIdLower_le_of_isMinOn hV hH₁
                  (fun i : Fin (j₁ - 1 + 1) ↦ hw (emb_m (Fin.castLE (by omega) i)))
                  (fun S hS ↦ by
                    let emb_s : Fin (j₁ - 1 + 1) ↪ Fin m :=
                      ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
                    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hbracket_m (S.map emb_s) (hS.map (f := emb_s))
                    rw [Finset.sum_map] at hu hv
                    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩)
                  (fun _ _ hab ↦ hm_cone hab) hopt_m a'
                have h_congr_j₁ : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m)
                    (heq : k₁ = k₂) (i : Fin k₁),
                    isotoneIdLower (fun x : Fin k₁ ↦ z (emb_m (Fin.castLE hk₁ x))) V
                      (fun x ↦ w (emb_m (Fin.castLE hk₁ x)))
                      (fun x ↦ y (emb_m (Fin.castLE hk₁ x))) i =
                    isotoneIdLower (fun x : Fin k₂ ↦ z (emb_m (Fin.castLE hk₂ x))) V
                      (fun x ↦ w (emb_m (Fin.castLE hk₂ x)))
                      (fun x ↦ y (emb_m (Fin.castLE hk₂ x))) ⟨i.1, heq ▸ i.2⟩ := by
                  rintro k₁ _ hk₁ _ rfl _; rfl
                have h2 := h_congr_j₁ j₁ (j₁ - 1 + 1) (by omega) (by omega) (by omega) a
                exact le_trans h2.le h1
              have hm_le_gHat₁ : m_m ⟨a.1, by omega⟩ ≤ gHat₁ (emb_j₁ a) := by
                by_cases ha_k : a.1 < k_start
                · exact hpre_kstart_le ⟨a.1, by omega⟩ ha_k
                · have ha_lo : k_start ≤ (emb_j₁ a).1 := by change k_start ≤ a.1; omega
                  have ha_hi : (emb_j₁ a).1 < m := lt_trans a.2 hj₁_lt_m
                  have hg_eq : gHat₁ (emb_j₁ a) = c := hg_const (emb_j₁ a) ha_lo ha_hi
                  rw [hg_eq]
                  obtain ⟨d', hd'_eq⟩ := Nat.exists_eq_add_of_le (not_lt.mp ha_k)
                  by_contra hgt; push Not at hgt
                  have hP : P d' := ⟨by omega, by
                    have heq : (⟨k_start + d', by omega⟩ : Fin m) = ⟨a.1, by omega⟩ := by
                      ext; dsimp only; omega
                    rw [heq]; exact hgt⟩
                  have hd'_ge : d₀ ≤ d' := Nat.find_min' hex_d hP
                  have ha_lt := a.2; dsimp only [j₁] at ha_lt
                  omega
              exact le_trans hm_le_on_j₁ hm_le_gHat₁
        have hmHat_cone : (fun a : Fin j₁ ↦ mHat (emb_j₁ a)) ∈
            isotoneCone (fun a : Fin j₁ ↦ z (emb_j₁ a)) :=
          fun _ _ hab ↦ isotoneIdLower_mem_isotoneCone hV hw hbracket hab
        exact hmin_j₁ hmHat_cone
    have h_second :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < j₁),
          w (emb_m i) * mixtureIdLoss V H₁ (gHat₁ (emb_m i)) (y (emb_m i))) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < j₁),
          w (emb_m i) * mixtureIdLoss V H₁ (mHat (emb_m i)) (y (emb_m i)) := by
      have hnot_lt : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < j₁) =
          Finset.univ.filter fun i : Fin m ↦ j₁ ≤ i.1 := by
        ext i; simp [not_lt]
      rw [hnot_lt]
      have hprev_or : j₁ = 0 ∨ ∃ h : 0 < j₁, m_m ⟨j₁ - 1, by omega⟩ ≤ c := by
        by_cases hj₁_zero : j₁ = 0
        · exact Or.inl hj₁_zero
        · have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero hj₁_zero
          refine Or.inr ⟨hj₁_pos, ?_⟩
          by_cases hd₀_zero : d₀ = 0
          · have hk_pos : 0 < k_start := by dsimp only [j₁] at hj₁_zero; omega
            have h1 := hpre_kstart_le ⟨j₁ - 1, by omega⟩ (by dsimp only [j₁]; omega)
            have hle_fin : (emb_m ⟨j₁ - 1, by omega⟩) ≤ ⟨k_start, by omega⟩ :=
              Fin.le_def.mpr (by change j₁ - 1 ≤ k_start; dsimp only [j₁]; omega)
            have h2 : gHat₁ (emb_m ⟨j₁ - 1, by omega⟩) ≤ c :=
              hgHat₁ (hz.monotone hle_fin)
            exact le_trans h1 h2
          · by_contra hgt; push Not at hgt
            have hP : P (d₀ - 1) := ⟨by dsimp only [j₁] at hj₁_lt_m; omega, by
              have heq : (⟨k_start + (d₀ - 1), by dsimp only [j₁] at hj₁_lt_m; omega⟩ : Fin m) =
                  ⟨j₁ - 1, by omega⟩ := by ext; dsimp only [j₁]; omega
              rw [heq]; exact hgt⟩
            exact Nat.find_min hex_d (Nat.sub_lt (Nat.pos_of_ne_zero hd₀_zero) zero_lt_one) hP
      have hjump_le := sum_mul_mixtureIdLoss_le_of_jump_isotoneIdLower (m := m)
        (fun _ _ hab ↦ hz hab) hV (H₁ := H₁) (fun i ↦ hw (emb_m i)) hbracket_m
        (fun _ _ hab ↦ isotoneIdLower_mem_isotoneCone hV hw hbracket hab)
        hj₁_lt_m hprev_or hd₀_gt fun a ha_ge ↦ by
          have ha_lo : k_start ≤ (emb_m a).1 := by
            change k_start ≤ a.1; dsimp only [j₁] at ha_ge; omega
          rw [← hg_const (emb_m a) ha_lo a.2]
          exact hmHat_le_gHat₁ (emb_m a)
      have hg_sdiff :
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j₁ ≤ i.1),
            w (emb_m i) * mixtureIdLoss V H₁ (gHat₁ (emb_m i)) (y (emb_m i))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j₁ ≤ i.1),
            w (emb_m i) * mixtureIdLoss V H₁ c (y (emb_m i)) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_ge : j₁ ≤ a.1 := (Finset.mem_filter.mp ha).2
        have ha_lo : k_start ≤ (emb_m a).1 := by
          change k_start ≤ a.1; dsimp only [j₁] at ha_ge; omega
        rw [hg_const (emb_m a) ha_lo a.2]
      rw [hg_sdiff]
      exact hjump_le
    linarith

/-- **Proposition 3.7 (Suffix Inequality, eq. `(eq:wts1_orig)`)**: Under the
hypotheses of `prop_main_prefix`, `gHat₁⁻` has weighted loss no greater than `gHat₁` on every
suffix `{z_{m+1}, ..., z_n}`. -/
theorem prop_main_suffix {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y gHat₁ : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    (m : ℕ) :
    ∑ ℓ ∈ suffixFinset n m, w ℓ * mixtureIdLoss V H₁ (isotoneIdLower z V w y ℓ) (y ℓ) ≤
      ∑ ℓ ∈ suffixFinset n m, w ℓ * mixtureIdLoss V H₁ (gHat₁ ℓ) (y ℓ) := by
  have hpre := prop_main_prefix hz hV hH₁ hw hbracket hgHat₁ hmin m
  have htot :
      (∑ ℓ : Fin n, w ℓ * mixtureIdLoss V H₁ (isotoneIdLower z V w y ℓ) (y ℓ)) =
        ∑ ℓ : Fin n, w ℓ * mixtureIdLoss V H₁ (gHat₁ ℓ) (y ℓ) :=
    le_antisymm (sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hgHat₁)
      (hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket))
  have hsplit1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin n ↦ ℓ.1 < m)
    (fun ℓ ↦ w ℓ * mixtureIdLoss V H₁ (isotoneIdLower z V w y ℓ) (y ℓ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin n ↦ ℓ.1 < m)
    (fun ℓ ↦ w ℓ * mixtureIdLoss V H₁ (gHat₁ ℓ) (y ℓ))
  have hsuf_flt : (Finset.univ.filter fun ℓ : Fin n ↦ ¬ ℓ.1 < m) = suffixFinset n m := by
    ext ℓ; simp [mem_suffixFinset_iff]
  rw [hsuf_flt] at hsplit1 hsplit2
  change (∑ ℓ ∈ prefixFinset n m, _) + (∑ ℓ ∈ suffixFinset n m, _) = _ at hsplit1 hsplit2
  linarith

/-- **Proposition 3.8**: If there exists a pair `(gHat₁, gHat₂)`
minimizing the bivariate isotonic regression objective `isoBregmanObj (mixtureIdLoss V H₁) h · · y`
over `isotoneCone z ×ˢ antitoneCone z`, then the extremal pair
`(gHat₁⁻(·; h(gHat₂)), gHat₂⁻(·; gHat₁⁻(·; h(gHat₂))))` is also a global minimizer. -/
theorem prop_minimizers {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {h : ℝ → ℝ} (hh : Antitone h) (y : Fin n → ℝ)
    (hw_nonneg : ∀ r : ℝ, 0 ≤ h r)
    (hbracket : ∀ (g₂ : Fin n → ℝ) (S : Finset (Fin n)), S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i)))
    {gHat₁ gHat₂ : Fin n → ℝ}
    (hgHat₁ : gHat₁ ∈ isotoneCone z) (hgHat₂ : gHat₂ ∈ antitoneCone z)
    (hmin : ∀ {g₁ g₂ : Fin n → ℝ}, g₁ ∈ isotoneCone z → g₂ ∈ antitoneCone z →
      isoBregmanObj (mixtureIdLoss V H₁) h gHat₁ gHat₂ y ≤
        isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) :
    let w : Fin n → ℝ := fun i ↦ h (gHat₂ i)
    let gHat₁_minus : Fin n → ℝ := isotoneIdLower z V w y
    let gHat₂_minus : Fin n → ℝ :=
      antitoneLSE z (fun _ ↦ 1) (fun i ↦ mixtureIdLoss V H₁ (gHat₁_minus i) (y i))
    gHat₁_minus ∈ isotoneCone z ∧
    gHat₂_minus ∈ antitoneCone z ∧
    ∀ {g₁ g₂ : Fin n → ℝ}, g₁ ∈ isotoneCone z → g₂ ∈ antitoneCone z →
      isoBregmanObj (mixtureIdLoss V H₁) h gHat₁_minus gHat₂_minus y ≤
        isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y := by
  intro w gHat₁_minus gHat₂_minus
  have h1 := prop_fixgi_isotone z hV (H₁ := H₁) gHat₂ y
    (fun i ↦ hw_nonneg (gHat₂ i)) (hbracket gHat₂)
  have h2 := prop_fixgi_antitone z (mixtureIdLoss V H₁) hh gHat₁_minus y
  refine ⟨h1.1, h2.1, fun {g₁ g₂} hg₁ hg₂ ↦ ?_⟩
  exact le_trans (h2.2.2 hgHat₂) (le_trans (h1.2.1 hgHat₁) (hmin hg₁ hg₂))

end Papers.arxiv_2106_15369
