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

public import Papers.arxiv_2106_15369.MixtureLoss
public import Papers.arxiv_2106_15369.OrderSensitivity
import Papers.arxiv_2106_15369.SimultaneousOptimality

/-!
# Generalizations to Partial Orders (Appendix A)

This module formalizes Appendix A (`\section{Generalizations to partial orders}`) of Mühlemann
and Ziegel (`arXiv:2106.15369v1`) for finite partially ordered covariate sets `z : ι → X`:

* `prop_fixed2_antitone` and `prop_fixed2_isotone`: Proposition A.1,
  characterizing the optimal antitonic `g₂` for fixed `g₁` via min-max / max-min empirical
  expectations and bracketing any optimal isotonic `g₁` for fixed `g₂` between `isotoneIdLower`
  and `isotoneIdUpper`.
* `lem_order2`: Lemma A.2, proving upper-set restriction dominance
  `gHat_{1;\bar{x}} ≤ gHat₁|_{\bar{x}}` for any upper set `\bar{x} ∈ inducedUpperSets z` and
  `λ ∈ [0, 1]`.
* `lem_index2`: Lemma A.3, proving that score-minimizing upper sets
  containing `\bar{x}` restrict to score-minimizing upper sets on `\mathcal{Z} \setminus \bar{x}`.
* `prop_main2_weighted`, `prop_main2_upper`, and `prop_main2_lower`: Proposition A.4, proving
  weighted bivariate optimality of `gHat₁⁻`, upper-set loss
  dominance on `U₀ ∈ inducedUpperSets z`, and the lower-set inequality `(eq:wts2)` on `U₀ᶜ`.
* `prop_minimizers2`: Proposition A.5, showing that whenever a
  bivariate minimizer exists on a partial order, the extremal pair `(gHat₁⁻, gHat₂⁻)` is also
  a global minimizer.
* `prop_criterion2_necessary`, `prop_criterion2_necessary_extremal`,
  `prop_criterion2_coordinate_iff`, and `prop_criterion2_sufficient`: Proposition A.6,
  characterizing simultaneous optimality on partial orders via
  optimality of `gHat₁⁻` on the superlevel upper sets `U_η = {z ∈ ℤ | η ≤ -gHat₂⁻(z)}`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

private lemma bregman_second_diff_po (h : ℝ → ℝ) (ℓ b x₂ : ℝ) :
    ((∫ u in (0 : ℝ)..x₂, h u) + h x₂ * (ℓ - x₂)) -
      ((∫ u in (0 : ℝ)..b, h u) + h b * (ℓ - b)) =
    (h x₂ - h b) * (ℓ - b) +
      ((∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) - h x₂ * (x₂ - b)) := by
  ring

private lemma bregman_concave_nonneg_po {h : ℝ → ℝ} (hh : Antitone h) (b x₂ : ℝ) :
    0 ≤ (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) - h x₂ * (x₂ - b) := by
  have hint2 : IntervalIntegrable h volume 0 b := hh.intervalIntegrable
  have hint3 : IntervalIntegrable h volume b x₂ := hh.intervalIntegrable
  have hsub : (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) = ∫ u in b..x₂, h u :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsub]
  rcases le_total b x₂ with hbx | hxb
  · have hconst : ∫ _ in b..x₂, h x₂ = h x₂ * (x₂ - b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hpos : 0 ≤ ∫ u in b..x₂, (h u - h x₂) := by
      refine intervalIntegral.integral_nonneg hbx fun u hu ↦ ?_
      exact sub_nonneg.mpr (hh hu.2)
    rw [intervalIntegral.integral_sub hint3 intervalIntegrable_const, hconst] at hpos
    linarith
  · rw [intervalIntegral.integral_symm x₂ b]
    have hconst : ∫ _ in x₂..b, h x₂ = h x₂ * (b - x₂) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hpos : 0 ≤ ∫ u in x₂..b, (h x₂ - h u) := by
      refine intervalIntegral.integral_nonneg hxb fun u hu ↦ ?_
      exact sub_nonneg.mpr (hh hu.1)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint3.symm, hconst] at hpos
    linarith

/-- Bivariate isotonic regression objective on an arbitrary finite index set `ι`. -/
@[nolint defsWithUnderscore]
noncomputable def isoBregmanObjPO {ι : Type*} [Fintype ι] (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (g₁ g₂ y : ι → ℝ) : ℝ :=
  ∑ i : ι, bregmanBayesScore (fun _ _ ↦ 0) L h (g₁ i) (g₂ i) (y i)

theorem isoBregmanObjPO_def {ι : Type*} [Fintype ι] (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (g₁ g₂ y : ι → ℝ) :
    isoBregmanObjPO L h g₁ g₂ y =
      ∑ i : ι, ((∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (L (g₁ i) (y i) - g₂ i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [bregmanBayesScore_apply, zero_add]

private lemma isoBregmanObjPO_eq_const_add_weighted {ι : Type*} [Fintype ι] (L : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ) (g₁ g₂ y : ι → ℝ) :
    isoBregmanObjPO L h g₁ g₂ y =
      (∑ i : ι, ((∫ u in (0 : ℝ)..(g₂ i), h u) - h (g₂ i) * g₂ i)) +
        ∑ i : ι, h (g₂ i) * L (g₁ i) (y i) := by
  rw [isoBregmanObjPO_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Proposition A.1(a)**: On a finite partially ordered covariate set
`z : ι → X`, for any fixed `g₁ : ι → ℝ` and antitone `h : ℝ → ℝ`, the antitonic least-squares
estimator `gHat₂⁻ = antitoneLSE z 1 (L(g₁, y))` admits the upper-set min-max / max-min
representation and minimizes `g₂ ↦ isoBregmanObjPO L h g₁ g₂ y` over `antitoneCone z`. -/
theorem prop_fixed2_antitone {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) (L : ℝ → ℝ → ℝ) {h : ℝ → ℝ} (hh : Antitone h) (g₁ y : ι → ℝ) :
    let ℓ : ι → ℝ := fun i ↦ L (g₁ i) (y i)
    let gHat₂ : ι → ℝ := antitoneLSE z (fun _ ↦ 1) ℓ
    gHat₂ ∈ antitoneCone z ∧
    (∀ i : ι,
      gHat₂ i = -((lowerSetsContaining z i).inf' (lowerSetsContaining_nonempty z i) fun L' ↦
        (upperSetsContaining z i).sup' (upperSetsContaining_nonempty z i) fun U' ↦
          weightedMean (fun _ ↦ (1 : ℝ)) (fun j ↦ -ℓ j) (U' ∩ L')) ∧
      gHat₂ i = -((upperSetsContaining z i).sup' (upperSetsContaining_nonempty z i) fun U' ↦
        (lowerSetsContaining z i).inf' (lowerSetsContaining_nonempty z i) fun L' ↦
          weightedMean (fun _ ↦ (1 : ℝ)) (fun j ↦ -ℓ j) (U' ∩ L'))) ∧
    ∀ {g₂ : ι → ℝ}, g₂ ∈ antitoneCone z →
      isoBregmanObjPO L h g₁ gHat₂ y ≤ isoBregmanObjPO L h g₁ g₂ y := by
  intro ℓ gHat₂
  refine ⟨antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) ℓ, fun j ↦ ?_, fun {g₂} hg₂ ↦ ?_⟩
  · have hanti : antitoneLSE z (fun _ ↦ 1) ℓ j = -isotoneLSE z (fun _ ↦ 1) (-ℓ) j := by
      rw [isotoneLSE_apply, neg_neg, neg_neg]
    have h1 := isotoneLSE_eq_inf'_sup' (x := z) (fun _ ↦ zero_lt_one) (-ℓ) j
    have h2 := isotoneLSE_eq_sup'_inf' (x := z) (fun _ ↦ zero_lt_one) (-ℓ) j
    refine ⟨?_, ?_⟩
    · change antitoneLSE z (fun _ ↦ 1) ℓ j = _
      rw [hanti, h1]
      refine congrArg Neg.neg
        (Finset.inf'_congr (lowerSetsContaining_nonempty z j) rfl fun L' _ ↦ ?_)
      refine Finset.sup'_congr (upperSetsContaining_nonempty z j) rfl fun U _ ↦ ?_
      simp only [Finset.inter_comm L' U]
      rfl
    · change antitoneLSE z (fun _ ↦ 1) ℓ j = _
      rw [hanti, h2]
      refine congrArg Neg.neg
        (Finset.sup'_congr (upperSetsContaining_nonempty z j) rfl fun U _ ↦ ?_)
      refine Finset.inf'_congr (lowerSetsContaining_nonempty z j) rfl fun L' _ ↦ ?_
      simp only [Finset.inter_comm U L']
      rfl
  · rw [← sub_nonneg, isoBregmanObjPO_def, isoBregmanObjPO_def, ← Finset.sum_sub_distrib]
    have hpoint :
        (∑ i : ι,
          (((∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (ℓ i - g₂ i)) -
            ((∫ u in (0 : ℝ)..(gHat₂ i), h u) + h (gHat₂ i) * (ℓ i - gHat₂ i)))) =
        (∑ i : ι, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) +
          ∑ i : ι,
            ((∫ u in (0 : ℝ)..(g₂ i), h u) -
              (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
              h (g₂ i) * (g₂ i - gHat₂ i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ bregman_second_diff_po h (ℓ i) (gHat₂ i) (g₂ i)
    have hneg_anti : (fun i ↦ -h (g₂ i)) ∈ antitoneCone z :=
      fun _ _ hij ↦ neg_le_neg (hh (hg₂ hij))
    have hvar := variational_antitoneLSE (z := ℓ) (fun _ ↦ zero_lt_one) hneg_anti
    have hself := sum_mul_sub_antitoneLSE_mul_self (x := z) (fun _ ↦ zero_lt_one) ℓ
    have hcomp := sum_mul_comp_antitoneLSE_mul_sub_eq_zero (x := z) (z := ℓ)
      (fun _ ↦ zero_lt_one) h
    simp only [one_mul] at hcomp
    have hlin : 0 ≤ ∑ i : ι, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i) := by
      have hsum_eq :
          (∑ i : ι, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) =
          -(∑ i : ι, 1 * (ℓ i - gHat₂ i) * (-h (g₂ i) - gHat₂ i)) -
            (∑ i : ι, 1 * (ℓ i - gHat₂ i) * gHat₂ i) -
            (∑ i : ι, h (gHat₂ i) * (ℓ i - gHat₂ i)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [gHat₂]; ring
      rw [hsum_eq, hself, hcomp]
      linarith
    have hdiv : 0 ≤ ∑ i : ι,
        ((∫ u in (0 : ℝ)..(g₂ i), h u) -
          (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
          h (g₂ i) * (g₂ i - gHat₂ i)) :=
      Finset.sum_nonneg fun i _ ↦ bregman_concave_nonneg_po hh (gHat₂ i) (g₂ i)
    rw [hpoint]
    linarith

/-- **Proposition A.1(b)**: On a finite partially ordered covariate set
`z : ι → X`, for fixed `g₂ : ι → ℝ` with nonnegative weights `w_i = h(g₂(z_i))` and bracketing,
`gHat₁⁻ = isotoneIdLower z V w y` achieves the minimum of `isoBregmanObjPO (mixtureIdLoss V H₁) h`
over `isotoneCone z`, and any optimal `gHat₁ ∈ isotoneCone z` satisfies
`isotoneIdLower z V w y i ≤ gHat₁ i ≤ isotoneIdUpper z V w y i` for all `i : ι`. -/
theorem prop_fixed2_isotone {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁] {h : ℝ → ℝ} (g₂ y : ι → ℝ)
    (hw : ∀ i : ι, 0 ≤ h (g₂ i))
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i))) :
    let w : ι → ℝ := fun i ↦ h (g₂ i)
    isotoneIdLower z V w y ∈ isotoneCone z ∧
    (∀ {g₁ : ι → ℝ}, g₁ ∈ isotoneCone z →
      isoBregmanObjPO (mixtureIdLoss V H₁) h (isotoneIdLower z V w y) g₂ y ≤
        isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y) ∧
    ((∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) →
      ∀ {gHat₁ : ι → ℝ}, gHat₁ ∈ isotoneCone z →
        (∀ {g₁ : ι → ℝ}, g₁ ∈ isotoneCone z →
          isoBregmanObjPO (mixtureIdLoss V H₁) h gHat₁ g₂ y ≤
            isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y) →
        ∀ i : ι, isotoneIdLower z V w y i ≤ gHat₁ i ∧ gHat₁ i ≤ isotoneIdUpper z V w y i) := by
  intro w
  refine ⟨isotoneIdLower_mem_isotoneCone hV hw hbracket, fun {g₁} hg₁ ↦ ?_,
    fun hH₁ {gHat₁} hgHat₁ hmin j ↦ ?_⟩
  · rw [isoBregmanObjPO_eq_const_add_weighted, isoBregmanObjPO_eq_const_add_weighted]
    linarith [sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hg₁]
  · have hmin' : IsMinOn (fun g ↦ ∑ i, w i * mixtureIdLoss V H₁ (g i) (y i))
        (isotoneCone z) gHat₁ := by
      intro g hg
      have hle := hmin hg
      rw [isoBregmanObjPO_eq_const_add_weighted, isoBregmanObjPO_eq_const_add_weighted] at hle
      change ∑ i, h (g₂ i) * mixtureIdLoss V H₁ (gHat₁ i) (y i) ≤
        ∑ i, h (g₂ i) * mixtureIdLoss V H₁ (g i) (y i)
      linarith
    exact ⟨isotoneIdLower_le_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin' j,
      le_isotoneIdUpper_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin' j⟩

/-- **Lemma A.2**: For any upper set `\bar{x} = U₀ ∈ inducedUpperSets z`
and `λ ∈ [0, 1]`, the subsample `T^λ`-estimator `gHat_{1;\bar{x}}` on `U₀` is pointwise bounded
above by the restriction `gHat₁|_{U₀}` of the full-sample estimator `gHat₁ = isotoneIdConvex`. -/
theorem lem_order2 {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {z : ι → X} {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z)
    (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (lam : ℝ) (j : U₀) :
    isotoneIdConvex (fun i : U₀ ↦ z i.1) V (fun i : U₀ ↦ w i.1) (fun i : U₀ ↦ y i.1) lam j ≤
      isotoneIdConvex z V w y lam j.1 := by
  let emb : U₀ ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  rw [isotoneIdConvex_def, isotoneIdConvex_def, Finset.sup'_le_iff]
  intro U' hU'
  obtain ⟨hU'_up, hj_U'⟩ := mem_upperSetsContaining_iff.mp hU'
  let U : Finset ι := U'.map emb
  have hU_cont : U ∈ upperSetsContaining z j.1 := by
    rw [mem_upperSetsContaining_iff]
    refine ⟨mem_inducedUpperSets_iff.mpr fun a b ha hab ↦ ?_,
      Finset.mem_map.mpr ⟨j, hj_U', rfl⟩⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    have hb₀ : b ∈ U₀ := (mem_inducedUpperSets_iff.mp hU₀) a'.2 hab
    have hb' : (⟨b, hb₀⟩ : U₀) ∈ U' := (mem_inducedUpperSets_iff.mp hU'_up) ha' hab
    exact Finset.mem_map.mpr ⟨⟨b, hb₀⟩, hb', rfl⟩
  refine le_trans ?_ (Finset.le_sup' (fun U₁ ↦
    (lowerSetsContaining z j.1).inf' (lowerSetsContaining_nonempty z j.1) fun L₁ ↦
      idFunctionalConvex V w y lam (U₁ ∩ L₁)) hU_cont)
  refine Finset.le_inf' (lowerSetsContaining_nonempty z j.1) _ fun L hL ↦ ?_
  obtain ⟨hL_low, hj_L⟩ := mem_lowerSetsContaining_iff.mp hL
  let L' : Finset U₀ := Finset.univ.filter fun i : U₀ ↦ i.1 ∈ L
  have hL'_cont : L' ∈ lowerSetsContaining (fun i : U₀ ↦ z i.1) j := by
    rw [mem_lowerSetsContaining_iff]
    refine ⟨mem_inducedLowerSets_iff.mpr fun a b hb hab ↦ ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_L⟩⟩
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ a, (mem_inducedLowerSets_iff.mp hL_low) hb.2 hab⟩
  have hinter : U ∩ L = (U' ∩ L').map emb := by
    ext k
    simp only [U, L', emb, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a', ha', rfl⟩, hkL⟩
      exact ⟨a', ⟨ha', hkL⟩, rfl⟩
    · rintro ⟨a', ⟨ha', ha'L⟩, rfl⟩
      exact ⟨⟨a', ha', rfl⟩, ha'L⟩
  have hsum_eq : ∀ x : ℝ, ∑ i ∈ U ∩ L, w i * V x (y i) =
      ∑ i ∈ U' ∩ L', w i.1 * V x (y i.1) := by
    intro x
    rw [hinter, Finset.sum_map]
    rfl
  have hlow_eq :
      idFunctionalLower V (fun i : U₀ ↦ w i.1) (fun i : U₀ ↦ y i.1) (U' ∩ L') =
      idFunctionalLower V w y (U ∩ L) := by
    simp only [idFunctionalLower_def, hsum_eq]
  have hhigh_eq :
      idFunctionalUpper V (fun i : U₀ ↦ w i.1) (fun i : U₀ ↦ y i.1) (U' ∩ L') =
      idFunctionalUpper V w y (U ∩ L) := by
    simp only [idFunctionalUpper_def, hsum_eq]
  have hval :
      idFunctionalConvex V (fun i : U₀ ↦ w i.1) (fun i : U₀ ↦ y i.1) lam (U' ∩ L') =
      idFunctionalConvex V w y lam (U ∩ L) := by
    simp only [idFunctionalConvex_def, hlow_eq, hhigh_eq]
  rw [← hval]
  exact Finset.inf'_le (fun L₁ ↦
    idFunctionalConvex V (fun i : U₀ ↦ w i.1) (fun i : U₀ ↦ y i.1) lam (U' ∩ L₁)) hL'_cont

/-- **Lemma A.3**: If `\bar{x} = U₀ ∈ inducedUpperSets z` and
`U* ∈ inducedUpperSets z` minimizes `tailScore V w y η` over `inducedUpperSets z` with
`U₀ ⊆ U*`, then `U* ∩ U₀ᶜ` minimizes `tailScore` over `inducedUpperSets (z|_{U₀ᶜ})`. -/
theorem lem_index2 {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {z : ι → X} {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z)
    (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) {Ustar : Finset ι}
    (hmin : ∀ U ∈ inducedUpperSets z, tailScore V w y η Ustar ≤ tailScore V w y η U)
    (hsub : U₀ ⊆ Ustar) :
    let B := U₀ᶜ
    ∀ U' ∈ inducedUpperSets (fun i : B ↦ z i.1),
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η
        (Finset.univ.filter fun i : B ↦ i.1 ∈ Ustar) ≤
      tailScore V (fun i : B ↦ w i.1) (fun i : B ↦ y i.1) η U' :=
  lem_index_upperSet hU₀ V w y η hmin hsub

/-- **Proposition A.4**: On a finite partially ordered covariate set
`z : ι → X`, for fixed `g₂ : ι → ℝ` with nonnegative weights `w_i = h(g₂(z_i))`, the lower
estimator `gHat₁⁻ = isotoneIdLower z V (fun i ↦ h (g₂ i)) y` minimizes
`g₁ ↦ isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y` over all `g₁ ∈ isotoneCone z`. -/
theorem prop_main2_weighted {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁] {h : ℝ → ℝ} (g₂ y : ι → ℝ)
    (hw : ∀ i : ι, 0 ≤ h (g₂ i))
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i)))
    {g₁ : ι → ℝ} (hg₁ : g₁ ∈ isotoneCone z) :
    isoBregmanObjPO (mixtureIdLoss V H₁) h (isotoneIdLower z V (fun i ↦ h (g₂ i)) y) g₂ y ≤
      isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y :=
  (prop_fixed2_isotone z hV g₂ y hw hbracket).2.1 hg₁

private lemma tailScore_eq_po {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) (U : Finset ι) :
    tailScore V w y η U = ∑ i ∈ U, w i * V η (y i) := rfl

/-- **Proposition A.4 (Upper-Set Dominance)**: On a finite partially
ordered covariate set `z : ι → X`, for any weighted optimal isotonic solution
`gHat₁ ∈ isotoneCone z` and any upper set `U₀ ∈ inducedUpperSets z`,
`gHat₁⁻ = isotoneIdLower z V w y` has weighted loss no greater than `gHat₁` on `U₀`. -/
theorem prop_main2_upper {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    {w y gHat₁ : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j))
      (isotoneCone z) gHat₁)
    {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z) :
    ∑ i ∈ U₀, w i * mixtureIdLoss V H₁ (isotoneIdLower z V w y i) (y i) ≤
      ∑ i ∈ U₀, w i * mixtureIdLoss V H₁ (gHat₁ i) (y i) := by
  let mHat := isotoneIdLower z V w y
  have hmHat_le : ∀ j : ι, mHat j ≤ gHat₁ j := fun j ↦
    isotoneIdLower_le_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin j
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ U₀ w y mHat gHat₁]
  refine integral_nonpos_of_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [sub_nonpos]
  let A : Finset ι := geFinset mHat η
  let C : Finset ι := geFinset gHat₁ η
  have hA_up : A ∈ inducedUpperSets z :=
    mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
      mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans
        ((isotoneIdLower_mem_isotoneCone hV hw hbracket) hij))
  have hC_up : C ∈ inducedUpperSets z :=
    mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
      mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hgHat₁ hij))
  have hU'_up : A ∪ U₀ ∩ C ∈ inducedUpperSets z :=
    union_mem_inducedUpperSets hA_up (inter_mem_inducedUpperSets hU₀ hC_up)
  have hmin_tail := geFinset_isotoneIdLower_isMin_tailScore (x := z) hV hw hbracket η
    (A ∪ U₀ ∩ C) hU'_up
  have hAC : A ⊆ C := fun i hi ↦
    mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hmHat_le i))
  have hU₀_A : (U₀.filter fun i ↦ η ≤ mHat i) = U₀ ∩ A := by
    ext k; simp [A, geFinset_def]
  have hU₀_C : (U₀.filter fun i ↦ η ≤ gHat₁ i) = U₀ ∩ C := by
    ext k; simp [C, geFinset_def]
  have hsub_inter : U₀ ∩ A ⊆ U₀ ∩ C := Finset.inter_subset_inter Finset.Subset.rfl hAC
  have hsub_union : A ⊆ A ∪ U₀ ∩ C := Finset.subset_union_left
  have hsdiff_eq : (U₀ ∩ C) \ (U₀ ∩ A) = (A ∪ U₀ ∩ C) \ A := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
  have hdiff_tail := Finset.sum_sdiff_eq_sub hsub_inter (f := fun i ↦ w i * V η (y i))
  have hdiff_union := Finset.sum_sdiff_eq_sub hsub_union (f := fun i ↦ w i * V η (y i))
  rw [hsdiff_eq] at hdiff_tail
  simp only [tailScore_eq_po] at hmin_tail ⊢
  rw [hU₀_A, hU₀_C]
  linarith

/-- **Proposition A.4 (Lower-Set Inequality, eq. `(eq:wts2)`)**: Under the
hypotheses of `prop_main2_upper`, `gHat₁` has weighted loss no greater than `gHat₁⁻` on `U₀ᶜ`. -/
theorem prop_main2_lower {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    {w y gHat₁ : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j))
      (isotoneCone z) gHat₁)
    {U₀ : Finset ι} (hU₀ : U₀ ∈ inducedUpperSets z) :
    ∑ i ∈ U₀ᶜ, w i * mixtureIdLoss V H₁ (gHat₁ i) (y i) ≤
      ∑ i ∈ U₀ᶜ, w i * mixtureIdLoss V H₁ (isotoneIdLower z V w y i) (y i) := by
  have hup := prop_main2_upper z hV hH₁ hw hbracket hgHat₁ hmin hU₀
  have htot :
      (∑ i : ι, w i * mixtureIdLoss V H₁ (isotoneIdLower z V w y i) (y i)) =
        ∑ i : ι, w i * mixtureIdLoss V H₁ (gHat₁ i) (y i) :=
    le_antisymm (sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hgHat₁)
      (hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket))
  have hs1 := Finset.sum_add_sum_compl U₀
    (fun i ↦ w i * mixtureIdLoss V H₁ (isotoneIdLower z V w y i) (y i))
  have hs2 := Finset.sum_add_sum_compl U₀
    (fun i ↦ w i * mixtureIdLoss V H₁ (gHat₁ i) (y i))
  linarith

/-- **Proposition A.5**: On a finite partially ordered covariate set
`z : ι → X`, if there exists a pair `(gHat₁, gHat₂) ∈ isotoneCone z ×ˢ antitoneCone z`
minimizing `isoBregmanObjPO (mixtureIdLoss V H₁) h · · y`, then the extremal pair
`(gHat₁⁻(·; h(gHat₂)), gHat₂⁻(·; gHat₁⁻(·; h(gHat₂))))` is also a global minimizer. -/
theorem prop_minimizers2 {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁] {h : ℝ → ℝ} (hh : Antitone h) (y : ι → ℝ)
    (hw_nonneg : ∀ r : ℝ, 0 ≤ h r)
    (hbracket : ∀ (g₂ : ι → ℝ) (S : Finset ι), S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i)))
    {gHat₁ gHat₂ : ι → ℝ}
    (hgHat₁ : gHat₁ ∈ isotoneCone z) (hgHat₂ : gHat₂ ∈ antitoneCone z)
    (hmin : ∀ {g₁ g₂ : ι → ℝ}, g₁ ∈ isotoneCone z → g₂ ∈ antitoneCone z →
      isoBregmanObjPO (mixtureIdLoss V H₁) h gHat₁ gHat₂ y ≤
        isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y) :
    let w : ι → ℝ := fun i ↦ h (gHat₂ i)
    let gHat₁_minus : ι → ℝ := isotoneIdLower z V w y
    let gHat₂_minus : ι → ℝ :=
      antitoneLSE z (fun _ ↦ 1) (fun i ↦ mixtureIdLoss V H₁ (gHat₁_minus i) (y i))
    gHat₁_minus ∈ isotoneCone z ∧
    gHat₂_minus ∈ antitoneCone z ∧
    ∀ {g₁ g₂ : ι → ℝ}, g₁ ∈ isotoneCone z → g₂ ∈ antitoneCone z →
      isoBregmanObjPO (mixtureIdLoss V H₁) h gHat₁_minus gHat₂_minus y ≤
        isoBregmanObjPO (mixtureIdLoss V H₁) h g₁ g₂ y := by
  intro w gHat₁_minus gHat₂_minus
  have h1 := prop_fixed2_isotone z hV (H₁ := H₁) gHat₂ y
    (fun i ↦ hw_nonneg (gHat₂ i)) (hbracket gHat₂)
  have h2 := prop_fixed2_antitone z (mixtureIdLoss V H₁) hh gHat₁_minus y
  refine ⟨h1.1, h2.1, fun {g₁ g₂} hg₁ hg₂ ↦ ?_⟩
  exact le_trans (h2.2.2 hgHat₂) (le_trans (h1.2.1 hgHat₁) (hmin hg₁ hg₂))

/-- First-component elementary optimality on a general finite poset `z : ι → X`. -/
@[nolint defsWithUnderscore]
def IsElementaryFirstOptimalPO {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (g₁ y : ι → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧
    ∀ (η : ℝ) {g' : ι → ℝ}, g' ∈ isotoneCone z →
      ∑ i : ι, elemIdScore V η (g₁ i) (y i) ≤
        ∑ i : ι, elemIdScore V η (g' i) (y i)

theorem isElementaryFirstOptimalPO_iff {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (g₁ y : ι → ℝ) :
    IsElementaryFirstOptimalPO z V g₁ y ↔
      g₁ ∈ isotoneCone z ∧
        ∀ (η : ℝ) {g' : ι → ℝ}, g' ∈ isotoneCone z →
          ∑ i : ι, elemIdScore V η (g₁ i) (y i) ≤
            ∑ i : ι, elemIdScore V η (g' i) (y i) := Iff.rfl

/-- Unrestricted simultaneous optimality on a general finite poset `z : ι → X`. -/
@[nolint defsWithUnderscore]
def IsSimultaneouslyOptimalPO {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimalPO z V g₁ y ∧
    ∀ (η : ℝ) {g₁' g₂' : ι → ℝ}, g₁' ∈ isotoneCone z → g₂' ∈ antitoneCone z →
      ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : ι, elemBayesScore L η (g₁' i) (g₂' i) (y i)

theorem isSimultaneouslyOptimalPO_iff {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) :
    IsSimultaneouslyOptimalPO z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimalPO z V g₁ y ∧
        ∀ (η : ℝ) {g₁' g₂' : ι → ℝ}, g₁' ∈ isotoneCone z → g₂' ∈ antitoneCone z →
          ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : ι, elemBayesScore L η (g₁' i) (g₂' i) (y i) := Iff.rfl

/-- Coordinate-wise simultaneous optimality on a general finite poset `z : ι → X`: `g₁`
minimizes `eq:elem1` over `isotoneCone z`, `g₁` minimizes `eq:elem2(·, g₂)` over all
`g₁' ∈ isotoneCone z`, and `g₂` minimizes `eq:elem2(g₁, ·)` over all `g₂' ∈ antitoneCone z`. -/
@[nolint defsWithUnderscore]
def IsCoordinateSimultaneouslyOptimalPO {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimalPO z V g₁ y ∧
    (∀ (η : ℝ) {g₁' : ι → ℝ}, g₁' ∈ isotoneCone z →
      ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : ι, elemBayesScore L η (g₁' i) (g₂ i) (y i)) ∧
    ∀ (η : ℝ) {g₂' : ι → ℝ}, g₂' ∈ antitoneCone z →
      ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : ι, elemBayesScore L η (g₁ i) (g₂' i) (y i)

theorem isCoordinateSimultaneouslyOptimalPO_iff {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) :
    IsCoordinateSimultaneouslyOptimalPO z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimalPO z V g₁ y ∧
        (∀ (η : ℝ) {g₁' : ι → ℝ}, g₁' ∈ isotoneCone z →
          ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : ι, elemBayesScore L η (g₁' i) (g₂ i) (y i)) ∧
        ∀ (η : ℝ) {g₂' : ι → ℝ}, g₂' ∈ antitoneCone z →
          ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : ι, elemBayesScore L η (g₁ i) (g₂' i) (y i) := Iff.rfl

/-- Restricted simultaneous optimality on a general finite poset `z : ι → X` (where `g₁'` in
`eq:elem2` is restricted to isotonic solutions optimal for the first component `T`). -/
@[nolint defsWithUnderscore]
def IsRestrictedSimultaneouslyOptimalPO {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimalPO z V g₁ y ∧
    ∀ (η : ℝ) {g₁' g₂' : ι → ℝ},
      IsElementaryFirstOptimalPO z V g₁' y → g₂' ∈ antitoneCone z →
      ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : ι, elemBayesScore L η (g₁' i) (g₂' i) (y i)

theorem isRestrictedSimultaneouslyOptimalPO_iff {ι X : Type*} [LE X] [Fintype ι] (z : ι → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : ι → ℝ) :
    IsRestrictedSimultaneouslyOptimalPO z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimalPO z V g₁ y ∧
        ∀ (η : ℝ) {g₁' g₂' : ι → ℝ},
          IsElementaryFirstOptimalPO z V g₁' y → g₂' ∈ antitoneCone z →
          ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : ι, elemBayesScore L η (g₁' i) (g₂' i) (y i) := Iff.rfl

private lemma elemBayesScore_sum_eq_tail_po {ι : Type*} [Fintype ι]
    (L : ℝ → ℝ → ℝ) (η : ℝ) (g₁ g₂ y : ι → ℝ) :
    ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) =
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ η ≤ -g₂ i), (L (g₁ i) (y i) + η)) -
        ∑ _i : ι, if η ≤ 0 then η else 0 := by
  classical
  simp only [elemBayesScore_def, Finset.sum_sub_distrib, Finset.sum_filter]

private lemma integrable_finset_sum_po {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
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

private lemma geFinset_mem_inducedUpperSets_po {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {g : ι → ℝ} (hg : g ∈ isotoneCone x) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hg hij))

/-- First-component elementary optimality of `isotoneIdLower z V 1 y` on a general finite poset
`z : ι → X`. -/
theorem isElementaryFirstOptimalPO_isotoneIdLower {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) (y : ι → ℝ)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    IsElementaryFirstOptimalPO z V (isotoneIdLower z V (fun _ ↦ 1) y) y := by
  refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket, fun η {g'} hg' ↦ ?_⟩
  have htail := geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
    (fun _ ↦ zero_le_one) hbracket η (geFinset g' η) (geFinset_mem_inducedUpperSets_po hg' η)
  simp only [tailScore_eq_po] at htail
  have hdiff :
      (∑ i : ι, elemIdScore V η (isotoneIdLower z V (fun _ ↦ 1) y i) (y i)) -
        ∑ i : ι, elemIdScore V η (g' i) (y i) =
      (∑ i ∈ geFinset (isotoneIdLower z V (fun _ ↦ 1) y) η, (1 : ℝ) * V η (y i)) -
        ∑ i ∈ geFinset g' η, (1 : ℝ) * V η (y i) := by
    rw [← Finset.sum_sub_distrib]
    simp only [elemIdScore_sub_elemIdScore, geFinset_def, Finset.sum_filter, one_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Equivalence between `IsElementaryFirstOptimalPO` and minimizing
`∑ i, mixtureIdLoss V H₁ (g i) (y i)` on a general finite poset `z : ι → X`. -/
theorem isElementaryFirstOptimalPO_iff_isMinOn {ι X : Type*} [LE X] [Fintype ι]
    (z : ι → X) {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) (y : ι → ℝ)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)))
    {g₁ : ι → ℝ} :
    IsElementaryFirstOptimalPO z V g₁ y ↔
      g₁ ∈ isotoneCone z ∧
        IsMinOn (fun g ↦ ∑ i : ι, mixtureIdLoss V H₁ (g i) (y i)) (isotoneCone z) g₁ := by
  classical
  refine ⟨fun ⟨hg₁, hopt⟩ ↦ ⟨hg₁, fun g' hg' ↦ ?_⟩, fun ⟨hg₁, hmin⟩ ↦ ⟨hg₁, fun η {g'} hg' ↦ ?_⟩⟩
  · change (∑ i, mixtureIdLoss V H₁ (g₁ i) (y i)) ≤ ∑ i, mixtureIdLoss V H₁ (g' i) (y i)
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    have hmul :
        (∑ i : ι, (mixtureIdLoss V H₁ (g₁ i) (y i) - mixtureIdLoss V H₁ (g' i) (y i))) =
        ∑ i : ι, ((1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) -
          (1 : ℝ) * mixtureIdLoss V H₁ (g' i) (y i)) := by simp
    rw [hmul, sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
      (fun _ ↦ 1) y g₁ g']
    refine integral_nonpos_of_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [sub_nonpos]
    have hdiff :
        tailScore V (fun _ ↦ 1) y η (Finset.univ.filter fun i ↦ η ≤ g₁ i) -
          tailScore V (fun _ ↦ 1) y η (Finset.univ.filter fun i ↦ η ≤ g' i) =
        (∑ i : ι, elemIdScore V η (g₁ i) (y i)) -
          ∑ i : ι, elemIdScore V η (g' i) (y i) := by
      rw [← Finset.sum_sub_distrib]
      simp only [tailScore_eq_po, elemIdScore_sub_elemIdScore, Finset.sum_filter, one_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith [hopt η hg']
  · let mHat := isotoneIdLower z V (fun _ ↦ 1) y
    have hm_min :
        (∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i)) ≤
          ∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) :=
      sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV (fun _ ↦ zero_le_one) hbracket hg₁
    have hg_min_raw :
        (∑ i : ι, mixtureIdLoss V H₁ (g₁ i) (y i)) ≤
          ∑ i : ι, mixtureIdLoss V H₁ (mHat i) (y i) :=
      hmin (isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket)
    have hg_min :
        (∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i)) ≤
          ∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i) := by
      simpa only [one_mul] using hg_min_raw
    have heq_sum :
        (∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i)) =
          ∑ i : ι, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i) :=
      le_antisymm hg_min hm_min
    let diff : ℝ → ℝ := fun t ↦
      tailScore V (fun _ ↦ 1) y t (geFinset g₁ t) - tailScore V (fun _ ↦ 1) y t (geFinset mHat t)
    have hdiff_int : Integrable diff H₁ := by
      have hint := integrable_finset_sum_po Finset.univ
        (fun i t ↦ (1 : ℝ) * (elemIdScore V t (g₁ i) (y i) - elemIdScore V t (mHat i) (y i))) H₁
        fun i _ ↦ ((integrable_elemIdScore hV.monotone H₁ (g₁ i) (y i)).sub
          (integrable_elemIdScore hV.monotone H₁ (mHat i) (y i))).const_mul 1
      refine hint.congr (ae_of_all _ fun t ↦ ?_)
      simp only [diff, tailScore_eq_po, geFinset_def, Finset.sum_filter,
        elemIdScore_sub_elemIdScore]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_int_eq : ∫ t, diff t ∂H₁ = 0 := by
      have hsum :
          (∑ i : ι, ((1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) -
            (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i))) = ∫ t, diff t ∂H₁ := by
        rw [sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
          (fun _ ↦ 1) y g₁ mHat]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [diff, tailScore_eq_po, geFinset_def, Finset.sum_filter]
      rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
    have hdiff_nonneg : 0 ≤ᵐ[H₁] diff := ae_of_all _ fun t ↦ by
      dsimp only [diff, Pi.zero_apply]
      linarith [geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
        (fun _ ↦ zero_le_one) hbracket t (geFinset g₁ t)
        (geFinset_mem_inducedUpperSets_po hg₁ t)]
    have hae_zero : diff =ᵐ[H₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp h_int_eq
    have hdiff_eta : diff η = 0 := by
      by_contra hne
      have hpos_diff : 0 < diff η := lt_of_le_of_ne
        (by dsimp only [diff]
            linarith [geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
              (fun _ ↦ zero_le_one) hbracket η (geFinset g₁ η)
              (geFinset_mem_inducedUpperSets_po hg₁ η)])
        (Ne.symm hne)
      let S₁ := geFinset g₁ η
      let S₂ := geFinset mHat η
      have hex_above : ∃ δ₁ > 0, ∀ t ∈ Ioo (η - δ₁) η,
          (∀ i, η ≤ g₁ i → t ≤ g₁ i) ∧ (∀ i, η ≤ mHat i → t ≤ mHat i) :=
        ⟨1, zero_lt_one, fun t ht ↦ ⟨fun i hi ↦ le_trans ht.2.le hi,
          fun i hi ↦ le_trans ht.2.le hi⟩⟩
      have hex_below : ∃ δ₂ > 0, ∀ t ∈ Ioo (η - δ₂) η,
          (∀ i, ¬ η ≤ g₁ i → ¬ t ≤ g₁ i) ∧ (∀ i, ¬ η ≤ mHat i → ¬ t ≤ mHat i) := by
        let below := Finset.univ.filter fun i : ι ↦ g₁ i < η ∨ mHat i < η
        by_cases hb : below.Nonempty
        · let gap := below.inf' hb fun i ↦ min (if g₁ i < η then η - g₁ i else 1)
            (if mHat i < η then η - mHat i else 1)
          have hgap_pos : 0 < gap := by
            rw [Finset.lt_inf'_iff]
            intro i hi
            rcases (Finset.mem_filter.mp hi).2 with h1 | h2
            · refine lt_min (by simp [h1, sub_pos.mpr h1]) ?_
              split_ifs with h2' <;> linarith
            · refine lt_min ?_ (by simp [h2, sub_pos.mpr h2])
              split_ifs with h1' <;> linarith
          refine ⟨gap, hgap_pos, fun t ht ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
          · have hlt : g₁ i < η := not_le.mp hi
            have hi_mem : i ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hlt⟩
            have hle_gap : gap ≤ η - g₁ i := le_trans (Finset.inf'_le _ hi_mem)
              (le_trans (min_le_left _ _) (by simp [hlt]))
            linarith [ht.1]
          · have hlt : mHat i < η := not_le.mp hi
            have hi_mem : i ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hlt⟩
            have hle_gap : gap ≤ η - mHat i := le_trans (Finset.inf'_le _ hi_mem)
              (le_trans (min_le_right _ _) (by simp [hlt]))
            linarith [ht.1]
        · rw [Finset.not_nonempty_iff_eq_empty] at hb
          refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
          · exfalso
            have hmem : i ∈ below :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (not_le.mp hi)⟩
            simp [hb] at hmem
          · exfalso
            have hmem : i ∈ below :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (not_le.mp hi)⟩
            simp [hb] at hmem
      obtain ⟨δ₁, hδ₁, h1⟩ := hex_above
      obtain ⟨δ₂, hδ₂, h2⟩ := hex_below
      have hlc1 := hV.weightedSum_leftContinuous (fun _ ↦ 1) y S₁ η
      have hlc2 := hV.weightedSum_leftContinuous (fun _ ↦ 1) y S₂ η
      rw [Metric.continuousWithinAt_iff] at hlc1 hlc2
      obtain ⟨δ₃, hδ₃, hb1⟩ := hlc1 (diff η / 4) (by linarith)
      obtain ⟨δ₄, hδ₄, hb2⟩ := hlc2 (diff η / 4) (by linarith)
      let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
      have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
      have hsub_ae : Ioo (η - δ) η ⊆ {t | diff t ≠ 0} := by
        intro t ht
        rw [Set.mem_ofPred_eq]
        have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hδ_le34 : δ ≤ min δ₃ δ₄ := min_le_right _ _
        have ht1 : t ∈ Ioo (η - δ₁) η := ⟨by linarith [ht.1], ht.2⟩
        have ht2 : t ∈ Ioo (η - δ₂) η := ⟨by linarith [ht.1], ht.2⟩
        have hS₁_eq : geFinset g₁ t = S₁ := by
          ext i; simp only [S₁, mem_geFinset_iff]
          exact ⟨fun h ↦ by by_contra h'; exact (h2 t ht2).1 i h' h, fun h ↦ (h1 t ht1).1 i h⟩
        have hS₂_eq : geFinset mHat t = S₂ := by
          ext i; simp only [S₂, mem_geFinset_iff]
          exact ⟨fun h ↦ by by_contra h'; exact (h2 t ht2).2 i h' h, fun h ↦ (h1 t ht1).2 i h⟩
        have hdist : dist t η < min δ₃ δ₄ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith [ht.1]
        have hc1 := hb1 ht.2.le (lt_of_lt_of_le hdist (min_le_left _ _))
        have hc2 := hb2 ht.2.le (lt_of_lt_of_le hdist (min_le_right _ _))
        rw [Real.dist_eq, abs_lt] at hc1 hc2
        have hdiff_t :
            diff t = tailScore V (fun _ ↦ 1) y t S₁ - tailScore V (fun _ ↦ 1) y t S₂ := by
          dsimp only [diff]; rw [hS₁_eq, hS₂_eq]
        simp only [tailScore_eq_po] at hdiff_t
        have hdiff_eta_eq :
            diff η = (∑ i ∈ S₁, 1 * V η (y i)) - ∑ i ∈ S₂, 1 * V η (y i) := rfl
        linarith
      have hzero_meas : H₁ (Ioo (η - δ) η) = 0 :=
        measure_mono_null hsub_ae hae_zero
      exact (ne_of_gt (hH₁ (η - δ) η (by linarith))) hzero_meas
    have hopt_m := (isElementaryFirstOptimalPO_isotoneIdLower z hV y hbracket).2 η hg'
    have hdiff_eq :
        (∑ i : ι, elemIdScore V η (g₁ i) (y i)) -
          ∑ i : ι, elemIdScore V η (mHat i) (y i) = diff η := by
      rw [← Finset.sum_sub_distrib]
      simp only [diff, tailScore_eq_po, elemIdScore_sub_elemIdScore, geFinset_def,
        Finset.sum_filter, one_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith

private lemma inducedUpperSet_extend_opt {ι X : Type*} [LE X] [Fintype ι]
    {z : ι → X} {U : Finset ι} (hU : U ∈ inducedUpperSets z) {L : ℝ → ℝ → ℝ}
    {g₁ g₂ y : ι → ℝ} (η : ℝ) (hU_eq : U = Finset.univ.filter fun i : ι ↦ η ≤ -g₂ i)
    (hopt : ∀ {g₁' : ι → ℝ}, g₁' ∈ isotoneCone z →
      ∑ i : ι, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : ι, elemBayesScore L η (g₁' i) (g₂ i) (y i))
    {g' : U → ℝ} (hg' : g' ∈ isotoneCone (fun i : U ↦ z i.1)) :
    ∑ i : U, L (g₁ i.1) (y i.1) ≤ ∑ i : U, L (g' i) (y i.1) := by
  classical
  by_cases hne : U.Nonempty
  · have hatt : U.attach.Nonempty := Finset.attach_nonempty_iff.mpr hne
    let c₀ : ℝ := U.attach.inf' hatt (fun i : U ↦ g' i)
    let g₁_ext : ι → ℝ := fun i ↦ if hi : i ∈ U then g' ⟨i, hi⟩ else c₀
    have hg₁_ext : g₁_ext ∈ isotoneCone z := by
      intro a b hab
      dsimp only [g₁_ext]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · simp only [ha, hb, ↓reduceDIte]
        exact hg' hab
      · exfalso; exact hb ((mem_inducedUpperSets_iff.mp hU) ha hab)
      · simp only [ha, hb, ↓reduceDIte]
        exact Finset.inf'_le (f := fun i : U ↦ g' i) (Finset.mem_attach U ⟨b, hb⟩)
      · simp only [ha, hb, ↓reduceDIte]
        exact le_rfl
    have hopt' := hopt hg₁_ext
    rw [elemBayesScore_sum_eq_tail_po, elemBayesScore_sum_eq_tail_po, ← hU_eq] at hopt'
    have hsum_lhs :
        (∑ i ∈ U, (L (g₁ i) (y i) + η)) =
        (∑ i : U, L (g₁ i.1) (y i.1)) + ∑ _i : U, η := by
      rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
    have hsum_rhs :
        (∑ i ∈ U, (L (g₁_ext i) (y i) + η)) =
        (∑ i : U, L (g' i) (y i.1)) + ∑ _i : U, η := by
      rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g₁_ext, i.2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h_empty : IsEmpty U := ⟨fun x ↦ by
      have hx : x.1 ∈ U := x.2
      simp only [hne, Finset.notMem_empty] at hx⟩
    simp

/-- **Proposition A.6 (Necessity)**: If `(gHat₁, gHat₂)` is
unrestrictedly simultaneously optimal on `z : ι → X`, then for every threshold `η : ℝ`, on the
superlevel set `U_η = {i : ι | η ≤ -gHat₂ i} ∈ inducedUpperSets z` assumed by `gHat₂`, the
restriction `gHat₁|_{U_η}` minimizes `∑ i : U_η, L (g i) (y i.1)` over `isotoneCone (z|_{U_η})`. -/
theorem prop_criterion2_necessary {ι X : Type*} [LE X] [Fintype ι]
    (z : ι → X) {V L : ℝ → ℝ → ℝ} {gHat₁ gHat₂ y : ι → ℝ}
    (hsim : IsSimultaneouslyOptimalPO z V L gHat₁ gHat₂ y) (η : ℝ) :
    let U_eta : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂ i
    U_eta ∈ inducedUpperSets z ∧
      ∀ g' ∈ isotoneCone (fun i : U_eta ↦ z i.1),
        ∑ i : U_eta, L (gHat₁ i.1) (y i.1) ≤ ∑ i : U_eta, L (g' i) (y i.1) := by
  classical
  intro U_eta
  obtain ⟨_, hgHat₂, _, hopt2⟩ := hsim
  have hU_up : U_eta ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ b, ?_⟩
    linarith [hgHat₂ hab]
  exact ⟨hU_up, fun _ hg' ↦ inducedUpperSet_extend_opt hU_up η rfl
    (fun hg₁' ↦ hopt2 η hg₁' hgHat₂) hg'⟩

/-- **Proposition A.6 (Necessity for the Extremal Pair)**: If *any*
unrestricted simultaneously optimal pair `(gHat₁, gHat₂)` exists on `z : ι → X` for
`L = mixtureIdLoss V H₁`, then the canonical extremal pair `(gHat₁⁻, gHat₂⁻)` is also
unrestrictedly simultaneously optimal and `gHat₁⁻|_{U_η}` is optimal on every superlevel set
`U_η = {i : ι | η ≤ -gHat₂⁻ i} ∈ inducedUpperSets z`. -/
theorem prop_criterion2_necessary_extremal {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    (hL : ∀ x₁ y₀ : ℝ, L x₁ y₀ = mixtureIdLoss V H₁ x₁ y₀)
    {gHat₁ gHat₂ y : ι → ℝ}
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)))
    (hsim : IsSimultaneouslyOptimalPO z V L gHat₁ gHat₂ y) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsSimultaneouslyOptimalPO z V L gHat₁_minus gHat₂_minus y ∧
      ∀ (η : ℝ),
        let U_eta : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂_minus i
        ∀ g' ∈ isotoneCone (fun i : U_eta ↦ z i.1),
          ∑ i : U_eta, L (gHat₁_minus i.1) (y i.1) ≤ ∑ i : U_eta, L (g' i) (y i.1) := by
  classical
  intro gHat₁_minus gHat₂_minus
  obtain ⟨_, hgHat₂, hopt1, hopt2⟩ := hsim
  have hgHat₁_min := (isElementaryFirstOptimalPO_iff_isMinOn z hV hH₁ y hbracket).mp hopt1
  have hsim_ext : IsSimultaneouslyOptimalPO z V L gHat₁_minus gHat₂_minus y := by
    refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket,
      antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _,
      isElementaryFirstOptimalPO_isotoneIdLower z hV y hbracket,
      fun η {g₁' g₂'} hg₁' hg₂' ↦ ?_⟩
    have hcomp := hopt2 η hg₁' hg₂'
    rw [elemBayesScore_sum_eq_tail_po, elemBayesScore_sum_eq_tail_po] at hcomp ⊢
    let U : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂ i
    have hU_up : U ∈ inducedUpperSets z := by
      rw [mem_inducedUpperSets_iff]
      intro a b ha hab
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ b, ?_⟩
      linarith [hgHat₂ hab]
    have hstep1 := (antitoneLSE_neg_superlevel_isMinOn_upperSets z
      (fun i ↦ L (gHat₁_minus i) (y i)) η).2 U hU_up
    have hup := prop_main2_upper z hV hH₁ (fun _ ↦ zero_le_one) hbracket hgHat₁_min.1
      (by simpa only [one_mul] using hgHat₁_min.2) hU_up
    simp only [one_mul, ← hL] at hup
    have hstep2 :
        ∑ i ∈ U, (L (gHat₁_minus i) (y i) + η) ≤ ∑ i ∈ U, (L (gHat₁ i) (y i) + η) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith [hup]
    linarith
  exact ⟨hsim_ext, fun η ↦ (prop_criterion2_necessary z hsim_ext η).2⟩

/-- **Proposition A.6 (Coordinate-Wise Equivalence)**: On a general
finite poset `z : ι → X`, the canonical extremal pair `(gHat₁⁻, gHat₂⁻)` is coordinate-wise
simultaneously optimal (`IsCoordinateSimultaneouslyOptimalPO`) **if and only if** on every
superlevel set `U_η = {i : ι | η ≤ -gHat₂⁻ i} ∈ inducedUpperSets z`, `gHat₁⁻|_{U_η}` minimizes
`∑ i : U_η, L (g i) (y i.1)` over `isotoneCone (z|_{U_η})`. -/
theorem prop_criterion2_coordinate_iff {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) (y : ι → ℝ)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsCoordinateSimultaneouslyOptimalPO z V L gHat₁_minus gHat₂_minus y ↔
      ∀ (η : ℝ),
        let U_eta : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂_minus i
        ∀ g' ∈ isotoneCone (fun i : U_eta ↦ z i.1),
          ∑ i : U_eta, L (gHat₁_minus i.1) (y i.1) ≤ ∑ i : U_eta, L (g' i) (y i.1) := by
  classical
  intro gHat₁_minus gHat₂_minus
  have hg1_iso : gHat₁_minus ∈ isotoneCone z :=
    isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket
  have hg2_anti : gHat₂_minus ∈ antitoneCone z :=
    antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _
  refine ⟨fun ⟨_, _, _, hopt_g1, _⟩ η g' hg' ↦ ?_, fun hcrit ↦ ?_⟩
  · have hU_up : (Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂_minus i) ∈ inducedUpperSets z :=
      (antitoneLSE_neg_superlevel_isMinOn_upperSets z (fun i ↦ L (gHat₁_minus i) (y i)) η).1
    exact inducedUpperSet_extend_opt hU_up η rfl (hopt_g1 η) hg'
  · refine ⟨hg1_iso, hg2_anti, isElementaryFirstOptimalPO_isotoneIdLower z hV y hbracket,
      fun η {g₁'} hg₁' ↦ ?_, fun η {g₂'} hg₂' ↦ ?_⟩
    · rw [elemBayesScore_sum_eq_tail_po, elemBayesScore_sum_eq_tail_po]
      let U_eta : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -gHat₂_minus i
      have hres := hcrit η (fun i : U_eta ↦ g₁' i.1) (fun _ _ hij ↦ hg₁' hij)
      have hcoe1 : (∑ i ∈ U_eta, L (gHat₁_minus i) (y i)) =
          ∑ i : U_eta, L (gHat₁_minus i.1) (y i.1) :=
        (Finset.sum_coe_sort U_eta fun i ↦ L (gHat₁_minus i) (y i)).symm
      have hcoe2 : (∑ i ∈ U_eta, L (g₁' i) (y i)) =
          ∑ i : U_eta, L (g₁' i.1) (y i.1) :=
        (Finset.sum_coe_sort U_eta fun i ↦ L (g₁' i) (y i)).symm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcoe1, hcoe2]
      linarith
    · rw [elemBayesScore_sum_eq_tail_po, elemBayesScore_sum_eq_tail_po]
      let U' : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -g₂' i
      have hU'_up : U' ∈ inducedUpperSets z := by
        rw [mem_inducedUpperSets_iff]
        intro a b ha hab
        rw [Finset.mem_filter] at ha ⊢
        refine ⟨Finset.mem_univ b, ?_⟩
        linarith [hg₂' hab]
      have hstep1 := (antitoneLSE_neg_superlevel_isMinOn_upperSets z
        (fun i ↦ L (gHat₁_minus i) (y i)) η).2 U' hU'_up
      linarith

/-- **Proposition A.6 (Sufficiency under `T`-Optimal Restriction)**:
On a finite partially ordered covariate set `z : ι → X` with `L = mixtureIdLoss V H₁` and strictly
positive `H₁`, when competing `g₁'` in eq. `(eq:elem2)` are restricted to `T`-optimal isotonic
solutions (`IsElementaryFirstOptimalPO`), the canonical extremal pair `(gHat₁⁻, gHat₂⁻)` is
unconditionally simultaneously optimal (`IsRestrictedSimultaneouslyOptimalPO`). -/
theorem prop_criterion2_sufficient {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (z : ι → X) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    (hL : ∀ x₁ y₀ : ℝ, L x₁ y₀ = mixtureIdLoss V H₁ x₁ y₀)
    (y : ι → ℝ)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsRestrictedSimultaneouslyOptimalPO z V L gHat₁_minus gHat₂_minus y := by
  classical
  intro gHat₁_minus gHat₂_minus
  refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket,
    antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _,
    isElementaryFirstOptimalPO_isotoneIdLower z hV y hbracket,
    fun η {g₁' g₂'} hg₁'_opt hg₂'_anti ↦ ?_⟩
  rw [elemBayesScore_sum_eq_tail_po, elemBayesScore_sum_eq_tail_po]
  let U' : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -g₂' i
  have hU'_up : U' ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ b, ?_⟩
    linarith [hg₂'_anti hab]
  have hstep1 := (antitoneLSE_neg_superlevel_isMinOn_upperSets z
    (fun i ↦ L (gHat₁_minus i) (y i)) η).2 U' hU'_up
  have hg₁'_min := (isElementaryFirstOptimalPO_iff_isMinOn z hV hH₁ y hbracket).mp hg₁'_opt
  have hup := prop_main2_upper z hV hH₁ (fun _ ↦ zero_le_one) hbracket hg₁'_min.1
    (by simpa only [one_mul] using hg₁'_min.2) hU'_up
  simp only [one_mul, ← hL] at hup
  have hstep2 :
      ∑ i ∈ U', (L (gHat₁_minus i) (y i) + η) ≤ ∑ i ∈ U', (L (g₁' i) (y i) + η) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hup]
  linarith

end Papers.arxiv_2106_15369
