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
import Papers.arxiv_2106_15369.PrefixDominance

/-!
# Simultaneously Optimal Solutions and Jump Criterion (Section 3.3)

This module formalizes Section 3.3 of Mühlemann and Ziegel
(`arXiv:2106.15369v1`):

* `IsElementaryFirstOptimal`, `IsSimultaneouslyOptimal`, `IsCoordinateSimultaneouslyOptimal`,
  and `IsRestrictedSimultaneouslyOptimal`: simultaneous minimization of the elementary scores
  `eq:elem1` and `eq:elem2` across all `η ∈ ℝ`.
* `isElementaryFirstOptimal_isotoneIdLower` and `isElementaryFirstOptimal_iff_isMinOn`:
  equivalence between elementary first-component optimality across all `η ∈ ℝ` and minimizing
  the unweighted mixture loss `mixtureIdLoss V H₁`.
* `antitoneLSE_neg_superlevel_isMinOn_upperSets` and `antitoneLSE_neg_superlevel_isMin`: for any
  `g₁` and `g₂⁻ = antitoneLSE z 1 (L(g₁, y))`, `{i | η ≤ -g₂⁻(z_i)}` minimizes
  `U ↦ ∑_{i ∈ U} (L(g₁(z_i), y_i) + η)` over all induced upper sets `U`.
* `prop_criterion_necessary`, `prop_criterion_necessary_extremal`, `prop_criterion_coordinate_iff`,
  and `isRestrictedSimultaneouslyOptimal_extremal`: Proposition 3.9,
  giving necessity of suffix optimality at downward jumps of `gHat₂⁻` for unrestricted
  simultaneous optimality, exact equivalence for coordinate-wise simultaneous optimality, and
  unconditional restricted simultaneous optimality when `g₁'` is restricted to `T`-optimal
  isotonic solutions. Constructive counterexamples (`fig_2biv_counterexample` for Figure 1 and
  errata counterexamples) live in `Papers.arxiv_2106_15369.Counterexamples`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

/-- Simultaneous optimality of `g₁ ∈ isotoneCone z` for the first-component elementary score
`eq:elem1` across all thresholds `η : ℝ`. -/
@[nolint defsWithUnderscore]
def IsElementaryFirstOptimal {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (g₁ y : Fin n → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧
    ∀ (η : ℝ) {g' : Fin n → ℝ}, g' ∈ isotoneCone z →
      ∑ i : Fin n, elemIdScore V η (g₁ i) (y i) ≤
        ∑ i : Fin n, elemIdScore V η (g' i) (y i)

theorem isElementaryFirstOptimal_iff {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (g₁ y : Fin n → ℝ) :
    IsElementaryFirstOptimal z V g₁ y ↔
      g₁ ∈ isotoneCone z ∧
        ∀ (η : ℝ) {g' : Fin n → ℝ}, g' ∈ isotoneCone z →
          ∑ i : Fin n, elemIdScore V η (g₁ i) (y i) ≤
            ∑ i : Fin n, elemIdScore V η (g' i) (y i) := Iff.rfl

/-- Unrestricted simultaneous optimality of `(g₁, g₂) ∈ isotoneCone z ×ˢ antitoneCone z` for both
elementary scores `eq:elem1` and `eq:elem2` across all thresholds `η : ℝ`. -/
@[nolint defsWithUnderscore]
def IsSimultaneouslyOptimal {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimal z V g₁ y ∧
    ∀ (η : ℝ) {g₁' g₂' : Fin n → ℝ}, g₁' ∈ isotoneCone z → g₂' ∈ antitoneCone z →
      ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂' i) (y i)

theorem isSimultaneouslyOptimal_iff {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) :
    IsSimultaneouslyOptimal z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimal z V g₁ y ∧
        ∀ (η : ℝ) {g₁' g₂' : Fin n → ℝ}, g₁' ∈ isotoneCone z → g₂' ∈ antitoneCone z →
          ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂' i) (y i) := Iff.rfl

/-- Coordinate-wise simultaneous optimality of `(g₁, g₂) ∈ isotoneCone z ×ˢ antitoneCone z`: `g₁`
minimizes `eq:elem1` over `isotoneCone z`, `g₁` minimizes `eq:elem2(·, g₂)` over all
`g₁' ∈ isotoneCone z`, and `g₂` minimizes `eq:elem2(g₁, ·)` over all `g₂' ∈ antitoneCone z`. -/
@[nolint defsWithUnderscore]
def IsCoordinateSimultaneouslyOptimal {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimal z V g₁ y ∧
    (∀ (η : ℝ) {g₁' : Fin n → ℝ}, g₁' ∈ isotoneCone z →
      ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂ i) (y i)) ∧
    ∀ (η : ℝ) {g₂' : Fin n → ℝ}, g₂' ∈ antitoneCone z →
      ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂' i) (y i)

theorem isCoordinateSimultaneouslyOptimal_iff {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) :
    IsCoordinateSimultaneouslyOptimal z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimal z V g₁ y ∧
        (∀ (η : ℝ) {g₁' : Fin n → ℝ}, g₁' ∈ isotoneCone z →
          ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂ i) (y i)) ∧
        ∀ (η : ℝ) {g₂' : Fin n → ℝ}, g₂' ∈ antitoneCone z →
          ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂' i) (y i) := Iff.rfl

/-- Simultaneous optimality of `(g₁, g₂)` when `g₁'` in `eq:elem2` is restricted to isotonic
solutions optimal for the first component `T` (as in `.tex:711-713`). -/
@[nolint defsWithUnderscore]
def IsRestrictedSimultaneouslyOptimal {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) : Prop :=
  g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
    IsElementaryFirstOptimal z V g₁ y ∧
    ∀ (η : ℝ) {g₁' g₂' : Fin n → ℝ},
      IsElementaryFirstOptimal z V g₁' y → g₂' ∈ antitoneCone z →
      ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
        ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂' i) (y i)

theorem isRestrictedSimultaneouslyOptimal_iff {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (g₁ g₂ y : Fin n → ℝ) :
    IsRestrictedSimultaneouslyOptimal z V L g₁ g₂ y ↔
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
        IsElementaryFirstOptimal z V g₁ y ∧
        ∀ (η : ℝ) {g₁' g₂' : Fin n → ℝ},
          IsElementaryFirstOptimal z V g₁' y → g₂' ∈ antitoneCone z →
          ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) ≤
            ∑ i : Fin n, elemBayesScore L η (g₁' i) (g₂' i) (y i) := Iff.rfl

private lemma tailScore_eq_so {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (η : ℝ) (U : Finset ι) :
    tailScore V w y η U = ∑ i ∈ U, w i * V η (y i) := rfl

private lemma integrable_finset_sum_so {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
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

private lemma geFinset_mem_inducedUpperSets_so {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {g : ι → ℝ} (hg : g ∈ isotoneCone x) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_geFinset_iff.mpr ((mem_geFinset_iff.mp hi).trans (hg hij))

/-- The minimal isotonic solution `isotoneIdLower z V 1 y` is elementary-first-optimal. -/
theorem isElementaryFirstOptimal_isotoneIdLower {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) (y : Fin n → ℝ)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    IsElementaryFirstOptimal z V (isotoneIdLower z V (fun _ ↦ 1) y) y := by
  refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket, fun η {g'} hg' ↦ ?_⟩
  have htail := geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
    (fun _ ↦ zero_le_one) hbracket η (geFinset g' η) (geFinset_mem_inducedUpperSets_so hg' η)
  simp only [tailScore_eq_so] at htail
  have hdiff :
      (∑ i : Fin n, elemIdScore V η (isotoneIdLower z V (fun _ ↦ 1) y i) (y i)) -
        ∑ i : Fin n, elemIdScore V η (g' i) (y i) =
      (∑ i ∈ geFinset (isotoneIdLower z V (fun _ ↦ 1) y) η, (1 : ℝ) * V η (y i)) -
        ∑ i ∈ geFinset g' η, (1 : ℝ) * V η (y i) := by
    rw [← Finset.sum_sub_distrib]
    simp only [elemIdScore_sub_elemIdScore, geFinset_def, Finset.sum_filter, one_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Equivalence between `IsElementaryFirstOptimal` and minimizing
`∑ i, mixtureIdLoss V H₁ (g i) (y i)` for any strictly positive mixing measure `H₁`. -/
theorem isElementaryFirstOptimal_iff_isMinOn {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) (y : Fin n → ℝ)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)))
    {g₁ : Fin n → ℝ} :
    IsElementaryFirstOptimal z V g₁ y ↔
      g₁ ∈ isotoneCone z ∧
        IsMinOn (fun g ↦ ∑ i : Fin n, mixtureIdLoss V H₁ (g i) (y i)) (isotoneCone z) g₁ := by
  refine ⟨fun ⟨hg₁, hopt⟩ ↦ ⟨hg₁, fun g' hg' ↦ ?_⟩, fun ⟨hg₁, hmin⟩ ↦ ⟨hg₁, fun η {g'} hg' ↦ ?_⟩⟩
  · change (∑ i, mixtureIdLoss V H₁ (g₁ i) (y i)) ≤ ∑ i, mixtureIdLoss V H₁ (g' i) (y i)
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    have hmul :
        (∑ i : Fin n, (mixtureIdLoss V H₁ (g₁ i) (y i) - mixtureIdLoss V H₁ (g' i) (y i))) =
        ∑ i : Fin n, ((1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) -
          (1 : ℝ) * mixtureIdLoss V H₁ (g' i) (y i)) := by simp
    rw [hmul, sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
      (fun _ ↦ 1) y g₁ g']
    refine integral_nonpos_of_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [sub_nonpos]
    have hdiff :
        tailScore V (fun _ ↦ 1) y η (Finset.univ.filter fun i ↦ η ≤ g₁ i) -
          tailScore V (fun _ ↦ 1) y η (Finset.univ.filter fun i ↦ η ≤ g' i) =
        (∑ i : Fin n, elemIdScore V η (g₁ i) (y i)) -
          ∑ i : Fin n, elemIdScore V η (g' i) (y i) := by
      rw [← Finset.sum_sub_distrib]
      simp only [tailScore_eq_so, elemIdScore_sub_elemIdScore, Finset.sum_filter, one_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith [hopt η hg']
  · let mHat := isotoneIdLower z V (fun _ ↦ 1) y
    have hm_min :
        (∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i)) ≤
          ∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) :=
      sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV (fun _ ↦ zero_le_one) hbracket hg₁
    have hg_min_raw :
        (∑ i : Fin n, mixtureIdLoss V H₁ (g₁ i) (y i)) ≤
          ∑ i : Fin n, mixtureIdLoss V H₁ (mHat i) (y i) :=
      hmin (isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket)
    have hg_min :
        (∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i)) ≤
          ∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i) := by
      simpa only [one_mul] using hg_min_raw
    have heq_sum :
        (∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i)) =
          ∑ i : Fin n, (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i) :=
      le_antisymm hg_min hm_min
    let diff : ℝ → ℝ := fun t ↦
      tailScore V (fun _ ↦ 1) y t (geFinset g₁ t) - tailScore V (fun _ ↦ 1) y t (geFinset mHat t)
    have hdiff_int : Integrable diff H₁ := by
      have hint := integrable_finset_sum_so Finset.univ
        (fun i t ↦ (1 : ℝ) * (elemIdScore V t (g₁ i) (y i) - elemIdScore V t (mHat i) (y i))) H₁
        fun i _ ↦ ((integrable_elemIdScore hV.monotone H₁ (g₁ i) (y i)).sub
          (integrable_elemIdScore hV.monotone H₁ (mHat i) (y i))).const_mul 1
      refine hint.congr (ae_of_all _ fun t ↦ ?_)
      simp only [diff, tailScore_eq_so, geFinset_def, Finset.sum_filter,
        elemIdScore_sub_elemIdScore]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_int_eq : ∫ t, diff t ∂H₁ = 0 := by
      have hsum :
          (∑ i : Fin n, ((1 : ℝ) * mixtureIdLoss V H₁ (g₁ i) (y i) -
            (1 : ℝ) * mixtureIdLoss V H₁ (mHat i) (y i))) = ∫ t, diff t ∂H₁ := by
        rw [sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
          (fun _ ↦ 1) y g₁ mHat]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [diff, tailScore_eq_so, geFinset_def, Finset.sum_filter]
      rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
    have hdiff_nonneg : 0 ≤ᵐ[H₁] diff := ae_of_all _ fun t ↦ by
      dsimp only [diff, Pi.zero_apply]
      linarith [geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
        (fun _ ↦ zero_le_one) hbracket t (geFinset g₁ t)
        (geFinset_mem_inducedUpperSets_so hg₁ t)]
    have hae_zero : diff =ᵐ[H₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp h_int_eq
    have hdiff_eta : diff η = 0 := by
      by_contra hne
      have hpos_diff : 0 < diff η := lt_of_le_of_ne
        (by dsimp only [diff]
            linarith [geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
              (fun _ ↦ zero_le_one) hbracket η (geFinset g₁ η)
              (geFinset_mem_inducedUpperSets_so hg₁ η)])
        (Ne.symm hne)
      let S₁ := geFinset g₁ η
      let S₂ := geFinset mHat η
      have hex_above : ∃ δ₁ > 0, ∀ t ∈ Ioo (η - δ₁) η,
          (∀ i, η ≤ g₁ i → t ≤ g₁ i) ∧ (∀ i, η ≤ mHat i → t ≤ mHat i) :=
        ⟨1, zero_lt_one, fun t ht ↦ ⟨fun i hi ↦ le_trans ht.2.le hi,
          fun i hi ↦ le_trans ht.2.le hi⟩⟩
      have hex_below : ∃ δ₂ > 0, ∀ t ∈ Ioo (η - δ₂) η,
          (∀ i, ¬ η ≤ g₁ i → ¬ t ≤ g₁ i) ∧ (∀ i, ¬ η ≤ mHat i → ¬ t ≤ mHat i) := by
        let below := Finset.univ.filter fun i : Fin n ↦ g₁ i < η ∨ mHat i < η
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
        simp only [tailScore_eq_so] at hdiff_t
        have hdiff_eta_eq :
            diff η = (∑ i ∈ S₁, 1 * V η (y i)) - ∑ i ∈ S₂, 1 * V η (y i) := rfl
        linarith
      have hzero_meas : H₁ (Ioo (η - δ) η) = 0 :=
        measure_mono_null hsub_ae hae_zero
      exact (ne_of_gt (hH₁ (η - δ) η (by linarith))) hzero_meas
    have hopt_m := (isElementaryFirstOptimal_isotoneIdLower z hV y hbracket).2 η hg'
    have hdiff_eq :
        (∑ i : Fin n, elemIdScore V η (g₁ i) (y i)) -
          ∑ i : Fin n, elemIdScore V η (mHat i) (y i) = diff η := by
      rw [← Finset.sum_sub_distrib]
      simp only [diff, tailScore_eq_so, elemIdScore_sub_elemIdScore, geFinset_def,
        Finset.sum_filter, one_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith

/-- Rewriting the second-component elementary score sum `eq:elem2` as a superlevel tail sum
`∑_{i : η ≤ -g₂(z_i)} (L(g₁(z_i), y_i) + η) - ∑_{i} 1{η ≤ 0} η` (line 722 of `.tex`). -/
theorem elemBayesScore_sum_eq_tail {n : ℕ} (L : ℝ → ℝ → ℝ) (η : ℝ) (g₁ g₂ y : Fin n → ℝ) :
    ∑ i : Fin n, elemBayesScore L η (g₁ i) (g₂ i) (y i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ η ≤ -g₂ i), (L (g₁ i) (y i) + η)) -
        ∑ _i : Fin n, if η ≤ 0 then η else 0 := by
  simp only [elemBayesScore_def, Finset.sum_sub_distrib, Finset.sum_filter]

/-- General superlevel-set minimality for `-antitoneLSE z 1 L` on any finite preordered/ordered
index set `ι`: for any `η : ℝ`, `{i | η ≤ -g₂⁻(z_i)}` minimizes `U ↦ ∑_{i ∈ U} (L(z_i) + η)`
over all induced upper sets `U ∈ inducedUpperSets z`. -/
theorem antitoneLSE_neg_superlevel_isMinOn_upperSets {ι X : Type*} [LE X] [Fintype ι]
    (z : ι → X) (L : ι → ℝ) (η : ℝ) :
    let g₂_minus : ι → ℝ := antitoneLSE z (fun _ ↦ 1) L
    let U_eta : Finset ι := Finset.univ.filter fun i : ι ↦ η ≤ -g₂_minus i
    U_eta ∈ inducedUpperSets z ∧
      ∀ U ∈ inducedUpperSets z,
        ∑ i ∈ U_eta, (L i + η) ≤ ∑ i ∈ U, (L i + η) := by
  classical
  intro g₂_minus U_eta
  have hg₂_anti : g₂_minus ∈ antitoneCone z :=
    antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) L
  have hU_eta_up : U_eta ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ b, ?_⟩
    linarith [hg₂_anti hab]
  refine ⟨hU_eta_up, fun U hU ↦ ?_⟩
  have hvar : ∀ {g : ι → ℝ}, g ∈ antitoneCone z →
      ∑ i : ι, (1 : ℝ) * (L i - g₂_minus i) * (g i - g₂_minus i) ≤ 0 := fun {g} hg ↦
    variational_antitoneLSE (x := z) (w := fun _ ↦ 1) (z := L) (fun _ ↦ zero_lt_one) hg
  have hpart1 :
      (∑ i ∈ U_eta, (L i + η)) =
      (∑ i ∈ U_eta ∩ U, (L i + η)) + ∑ i ∈ U_eta \ U, (L i + η) := by
    have hunion : (U_eta ∩ U) ∪ (U_eta \ U) = U_eta := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (U_eta ∩ U) (U_eta \ U) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have hpart2 :
      (∑ i ∈ U, (L i + η)) =
      (∑ i ∈ U_eta ∩ U, (L i + η)) + ∑ i ∈ U \ U_eta, (L i + η) := by
    have hunion : (U_eta ∩ U) ∪ (U \ U_eta) = U := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (U_eta ∩ U) (U \ U_eta) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).1
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  suffices h1 : ∑ i ∈ U_eta \ U, (L i + η) ≤ 0 by
    suffices h2 : 0 ≤ ∑ i ∈ U \ U_eta, (L i + η) by linarith
    let D := U \ U_eta
    have hD_part : D = (D.image g₂_minus).biUnion fun c ↦ D.filter fun i ↦ g₂_minus i = c := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hi ↦ ⟨g₂_minus i, ⟨i, hi, rfl⟩, hi, rfl⟩, ?_⟩
      rintro ⟨_, _, hi, _⟩; exact hi
    have hD_disj : Set.PairwiseDisjoint ↑(D.image g₂_minus)
        (fun c ↦ D.filter fun i ↦ g₂_minus i = c) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    have hsumD : (∑ i ∈ U \ U_eta, (L i + η)) = ∑ i ∈ D, (L i + η) := rfl
    rw [hsumD]
    conv_rhs => rw [hD_part]
    rw [Finset.sum_biUnion hD_disj]
    refine Finset.sum_nonneg fun c hc ↦ ?_
    obtain ⟨i₀, hi₀_D, hi₀_c⟩ := Finset.mem_image.mp hc
    have hc_gt : -η < c := by
      have hnot := (Finset.mem_sdiff.mp hi₀_D).2
      simp only [U_eta, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      linarith
    let S_c := D.filter fun i ↦ g₂_minus i = c
    let below_c := Finset.univ.filter fun j : ι ↦ g₂_minus j < c
    let eps : ℝ :=
      if hb : below_c.Nonempty then (below_c.inf' hb fun j ↦ c - g₂_minus j) / 2 else 1
    have heps_pos : 0 < eps := by
      dsimp only [eps]
      split_ifs with hb
      · apply half_pos
        rw [Finset.lt_inf'_iff]
        intro j hj
        linarith [(Finset.mem_filter.mp hj).2]
      · exact zero_lt_one
    let h_dn : ι → ℝ := fun i ↦ if i ∈ S_c then g₂_minus i - eps else g₂_minus i
    have hh_dn : h_dn ∈ antitoneCone z := by
      intro a b hab
      dsimp only [h_dn]
      by_cases hb_mem : b ∈ S_c <;> by_cases ha_mem : a ∈ S_c
      · simp only [hb_mem, ha_mem, ↓reduceIte]
        linarith [hg₂_anti hab]
      · simp only [hb_mem, ha_mem, ↓reduceIte]
        linarith [hg₂_anti hab, heps_pos]
      · simp only [hb_mem, ha_mem, ↓reduceIte]
        have ha_filt := Finset.mem_filter.mp ha_mem
        have ha_U : a ∈ U := (Finset.mem_sdiff.mp ha_filt.1).1
        have hb_U : b ∈ U := (mem_inducedUpperSets_iff.mp hU) ha_U hab
        have hb_ne : g₂_minus b ≠ c := by
          intro hbc
          have hb_not_u : b ∉ U_eta := by
            intro hbu
            simp only [U_eta, Finset.mem_filter, Finset.mem_univ, true_and] at hbu
            linarith
          exact hb_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_U, hb_not_u⟩, hbc⟩)
        have hb_lt : g₂_minus b < c :=
          lt_of_le_of_ne (ha_filt.2 ▸ hg₂_anti hab) hb_ne
        have hb_bel : b ∈ below_c := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_lt⟩
        have hne_bel : below_c.Nonempty := ⟨b, hb_bel⟩
        have heps_le : eps ≤ (c - g₂_minus b) / 2 := by
          dsimp only [eps]
          simp only [hne_bel, ↓reduceDIte]
          exact div_le_div_of_nonneg_right (Finset.inf'_le _ hb_bel) (by norm_num)
        linarith [ha_filt.2]
      · simp only [hb_mem, ha_mem, ↓reduceIte]
        exact hg₂_anti hab
    have hv := hvar hh_dn
    have hsum_v :
        (∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_dn i - g₂_minus i)) =
        eps * ∑ i ∈ S_c, (L i - c) := by
      have hterm : ∀ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_dn i - g₂_minus i) =
          if i ∈ S_c then eps * (L i - c) else 0 := by
        intro i
        dsimp only [h_dn]
        split_ifs with hi
        · rw [(Finset.mem_filter.mp hi).2]; ring
        · ring
      simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
    have hv' : 0 ≤ ∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_dn i - g₂_minus i) := by
      have hneg :
          (∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_dn i - g₂_minus i)) =
          -(∑ i : ι, (1 : ℝ) * (L i - g₂_minus i) * (h_dn i - g₂_minus i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [hsum_v] at hv'
    have hsum_lc : 0 ≤ ∑ i ∈ S_c, (L i - c) := nonneg_of_mul_nonneg_right hv' heps_pos
    refine le_trans hsum_lc (Finset.sum_le_sum fun i hi ↦ ?_)
    linarith
  let E := U_eta \ U
  have hE_part : E = (E.image g₂_minus).biUnion fun c ↦ E.filter fun i ↦ g₂_minus i = c := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun hi ↦ ⟨g₂_minus i, ⟨i, hi, rfl⟩, hi, rfl⟩, ?_⟩
    rintro ⟨_, _, hi, _⟩; exact hi
  have hE_disj : Set.PairwiseDisjoint ↑(E.image g₂_minus)
      (fun c ↦ E.filter fun i ↦ g₂_minus i = c) := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hsumE : (∑ i ∈ U_eta \ U, (L i + η)) = ∑ i ∈ E, (L i + η) := rfl
  rw [hsumE]
  conv_lhs => rw [hE_part]
  rw [Finset.sum_biUnion hE_disj]
  refine Finset.sum_nonpos fun c hc ↦ ?_
  obtain ⟨i₀, hi₀_E, hi₀_c⟩ := Finset.mem_image.mp hc
  have hc_le : c ≤ -η := by
    have hmem := (Finset.mem_sdiff.mp hi₀_E).1
    simp only [U_eta, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    linarith
  let T_c := E.filter fun i ↦ g₂_minus i = c
  let above_c := Finset.univ.filter fun j : ι ↦ c < g₂_minus j
  let eps' : ℝ :=
    if ha : above_c.Nonempty then (above_c.inf' ha fun j ↦ g₂_minus j - c) / 2 else 1
  have heps'_pos : 0 < eps' := by
    dsimp only [eps']
    split_ifs with ha
    · apply half_pos
      rw [Finset.lt_inf'_iff]
      intro j hj
      linarith [(Finset.mem_filter.mp hj).2]
    · exact zero_lt_one
  let h_up : ι → ℝ := fun i ↦ if i ∈ T_c then g₂_minus i + eps' else g₂_minus i
  have hh_up : h_up ∈ antitoneCone z := by
    intro a b hab
    dsimp only [h_up]
    by_cases hb_mem : b ∈ T_c <;> by_cases ha_mem : a ∈ T_c
    · simp only [hb_mem, ha_mem, ↓reduceIte]
      linarith [hg₂_anti hab]
    · simp only [hb_mem, ha_mem, ↓reduceIte]
      have hb_filt := Finset.mem_filter.mp hb_mem
      have hb_sdiff := Finset.mem_sdiff.mp hb_filt.1
      have ha_notU : a ∉ U := fun haU ↦ hb_sdiff.2 ((mem_inducedUpperSets_iff.mp hU) haU hab)
      have ha_ne : g₂_minus a ≠ c := by
        intro hac
        have ha_u : a ∈ U_eta := by
          simp only [U_eta, Finset.mem_filter, Finset.mem_univ, true_and]
          linarith
        exact ha_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_u, ha_notU⟩, hac⟩)
      have ha_gt : c < g₂_minus a :=
        lt_of_le_of_ne (hb_filt.2 ▸ hg₂_anti hab) (Ne.symm ha_ne)
      have ha_ab : a ∈ above_c := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_gt⟩
      have hne_ab : above_c.Nonempty := ⟨a, ha_ab⟩
      have heps'_le : eps' ≤ (g₂_minus a - c) / 2 := by
        dsimp only [eps']
        simp only [hne_ab, ↓reduceDIte]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ ha_ab) (by norm_num)
      linarith [hb_filt.2]
    · simp only [hb_mem, ha_mem, ↓reduceIte]
      linarith [hg₂_anti hab, heps'_pos]
    · simp only [hb_mem, ha_mem, ↓reduceIte]
      exact hg₂_anti hab
  have hv := hvar hh_up
  have hsum_v :
      (∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_up i - g₂_minus i)) =
      eps' * ∑ i ∈ T_c, (c - L i) := by
    have hterm : ∀ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_up i - g₂_minus i) =
        if i ∈ T_c then eps' * (c - L i) else 0 := by
      intro i
      dsimp only [h_up]
      split_ifs with hi
      · rw [(Finset.mem_filter.mp hi).2]; ring
      · ring
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
  have hv' : 0 ≤ ∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_up i - g₂_minus i) := by
    have hneg :
        (∑ i : ι, (1 : ℝ) * (g₂_minus i - L i) * (h_up i - g₂_minus i)) =
        -(∑ i : ι, (1 : ℝ) * (L i - g₂_minus i) * (h_up i - g₂_minus i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hsum_v] at hv'
  have hsum_cl : 0 ≤ ∑ i ∈ T_c, (c - L i) := nonneg_of_mul_nonneg_right hv' heps'_pos
  have hsum_le : ∑ i ∈ T_c, (L i - c) ≤ 0 := by
    have hneg : ∑ i ∈ T_c, (L i - c) = -(∑ i ∈ T_c, (c - L i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hsum_le
  linarith

/-- Specialization of `antitoneLSE_neg_superlevel_isMinOn_upperSets` to `Fin n` and
`L(g₁ i, y i)`. -/
theorem antitoneLSE_neg_superlevel_isMin {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (L : ℝ → ℝ → ℝ) (g₁ y : Fin n → ℝ) (η : ℝ) :
    let g₂_minus : Fin n → ℝ := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁ i) (y i))
    let U_eta : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η ≤ -g₂_minus i
    U_eta ∈ inducedUpperSets z ∧
      ∀ U ∈ inducedUpperSets z,
        ∑ i ∈ U_eta, (L (g₁ i) (y i) + η) ≤ ∑ i ∈ U, (L (g₁ i) (y i) + η) :=
  antitoneLSE_neg_superlevel_isMinOn_upperSets z (fun i ↦ L (g₁ i) (y i)) η

/-- Suffix jump optimality: if `gHat₁ ∈ isotoneCone z` minimizes the unweighted mixture loss and
has a strict upward jump `gHat₁(z_{m-1}) < gHat₁(z_m)`, then `gHat₁|_{m:n}` minimizes the mixture
loss over all isotonic functions on `suffixFinset n m`. -/
private lemma cor_opt_suffix {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X} (hz : StrictMono z)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {y gHat₁ : Fin n → ℝ}
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)))
    (hgHat₁ : gHat₁ ∈ isotoneCone z)
    (hmin : IsMinOn (fun g ↦ ∑ j, mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone z) gHat₁)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < n)
    (hjump : gHat₁ ⟨m - 1, by omega⟩ < gHat₁ ⟨m, hm⟩) :
    ∀ g' ∈ isotoneCone (fun i : suffixFinset n m ↦ z i.1),
      ∑ i : suffixFinset n m, mixtureIdLoss V H₁ (gHat₁ i.1) (y i.1) ≤
        ∑ i : suffixFinset n m, mixtureIdLoss V H₁ (g' i) (y i.1) := by
  intro g' hg'
  let U₀ : Finset (Fin n) := suffixFinset n m
  let emb : U₀ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hU₀_up : U₀ ∈ inducedUpperSets z := suffixFinset_mem_inducedUpperSets hz m
  have hgap : ∀ a ∈ U₀ᶜ, ∀ b ∈ U₀, gHat₁ a < gHat₁ b := by
    intro a ha b hb
    rw [suffixFinset_compl, mem_prefixFinset_iff] at ha
    rw [mem_suffixFinset_iff] at hb
    have ha_le : a ≤ ⟨m - 1, by omega⟩ := Fin.le_def.mpr (by change a.1 ≤ m - 1; omega)
    have hb_ge : (⟨m, hm⟩ : Fin n) ≤ b := Fin.le_def.mpr hb
    exact lt_of_le_of_lt (hgHat₁ (hz.monotone ha_le))
      (lt_of_lt_of_le hjump (hgHat₁ (hz.monotone hb_ge)))
  have hmin_w : IsMinOn (fun g ↦ ∑ j, (1 : ℝ) * mixtureIdLoss V H₁ (g j) (y j))
      (isotoneCone z) gHat₁ := by
    intro g hg; simpa only [one_mul] using hmin hg
  have hae_min : ∀ᵐ η ∂H₁, ∀ U ∈ inducedUpperSets z,
      tailScore V (fun _ ↦ 1) y η (geFinset gHat₁ η) ≤ tailScore V (fun _ ↦ 1) y η U := by
    let mHat := isotoneIdLower z V (fun _ ↦ 1) y
    have hm_min := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV
      (fun _ ↦ zero_le_one) hbracket hgHat₁
    have hg_min := hmin_w (isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket)
    have heq_sum :
        (∑ k, (1 : ℝ) * mixtureIdLoss V H₁ (mHat k) (y k)) =
          ∑ k, (1 : ℝ) * mixtureIdLoss V H₁ (gHat₁ k) (y k) := le_antisymm hm_min hg_min
    let diff : ℝ → ℝ := fun η ↦
      tailScore V (fun _ ↦ 1) y η (geFinset gHat₁ η) -
        tailScore V (fun _ ↦ 1) y η (geFinset mHat η)
    have hdiff_int : Integrable diff H₁ := by
      have hint := integrable_finset_sum_so Finset.univ
        (fun k η ↦ (1 : ℝ) * (elemIdScore V η (gHat₁ k) (y k) -
          elemIdScore V η (mHat k) (y k))) H₁
        fun k _ ↦ ((integrable_elemIdScore hV.monotone H₁ (gHat₁ k) (y k)).sub
          (integrable_elemIdScore hV.monotone H₁ (mHat k) (y k))).const_mul 1
      refine hint.congr (ae_of_all _ fun η ↦ ?_)
      simp only [diff, tailScore_eq_so, geFinset_def, Finset.sum_filter,
        elemIdScore_sub_elemIdScore]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have h_int_eq : ∫ η, diff η ∂H₁ = 0 := by
      have hsum :
          (∑ k, ((1 : ℝ) * mixtureIdLoss V H₁ (gHat₁ k) (y k) -
            (1 : ℝ) * mixtureIdLoss V H₁ (mHat k) (y k))) = ∫ η, diff η ∂H₁ := by
        rw [sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
          (fun _ ↦ 1) y gHat₁ mHat]
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        simp only [diff, tailScore_eq_so, geFinset_def, Finset.sum_filter]
      rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
    have hdiff_nonneg : 0 ≤ᵐ[H₁] diff := ae_of_all _ fun η ↦ by
      dsimp only [diff, Pi.zero_apply]
      linarith [geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
        (fun _ ↦ zero_le_one) hbracket η (geFinset gHat₁ η)
        (geFinset_mem_inducedUpperSets_so hgHat₁ η)]
    have hae_zero : diff =ᵐ[H₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp h_int_eq
    filter_upwards [hae_zero] with η hη U hU
    rw [sub_eq_zero.mp hη]
    exact geFinset_isotoneIdLower_isMin_tailScore (x := z) hV (w := fun _ ↦ 1) (y := y)
      (fun _ ↦ zero_le_one) hbracket η U hU
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  have hmul :
      (∑ i : U₀, (mixtureIdLoss V H₁ (gHat₁ i.1) (y i.1) -
        mixtureIdLoss V H₁ (g' i) (y i.1))) =
      ∑ i : U₀, ((1 : ℝ) * mixtureIdLoss V H₁ (gHat₁ i.1) (y i.1) -
        (1 : ℝ) * mixtureIdLoss V H₁ (g' i) (y i.1)) := by simp
  rw [hmul, sum_mul_mixtureIdLoss_sub_eq_integral hV.monotone H₁ Finset.univ
    (fun _ ↦ 1) (fun i : U₀ ↦ y i.1) (fun i : U₀ ↦ gHat₁ i.1) g']
  refine integral_nonpos_of_ae ?_
  filter_upwards [hae_min] with η hη_min
  dsimp only [Pi.zero_apply]
  rw [sub_nonpos]
  let U' : Finset (Fin n) := (geFinset g' η).map emb
  have hU'_up : U' ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    have hb₀ : b ∈ U₀ := (mem_inducedUpperSets_iff.mp hU₀_up) a'.2 hab
    have hb' : (⟨b, hb₀⟩ : U₀) ∈ geFinset g' η :=
      mem_geFinset_iff.mpr ((mem_geFinset_iff.mp ha').trans (hg' hab))
    exact Finset.mem_map.mpr ⟨⟨b, hb₀⟩, hb', rfl⟩
  have hrhs_eq :
      tailScore V (fun _ ↦ 1) (fun i : U₀ ↦ y i.1) η
        (Finset.univ.filter fun i : U₀ ↦ η ≤ g' i) =
      tailScore V (fun _ ↦ 1) y η U' := by
    simp only [tailScore_eq_so, U', Finset.sum_map, emb, Function.Embedding.coeFn_mk]
    rfl
  rw [hrhs_eq]
  by_cases hdisj : Disjoint (geFinset gHat₁ η) U₀ᶜ
  · have hsub_U₀ : geFinset gHat₁ η ⊆ U₀ := by
      intro k hk
      by_contra hk_not
      exact Finset.disjoint_left.mp hdisj hk (Finset.mem_compl.mpr hk_not)
    have hlhs_eq :
        tailScore V (fun _ ↦ 1) (fun i : U₀ ↦ y i.1) η
          (Finset.univ.filter fun i : U₀ ↦ η ≤ gHat₁ i.1) =
        tailScore V (fun _ ↦ 1) y η (geFinset gHat₁ η) := by
      have hmap_eq :
          (Finset.univ.filter fun i : U₀ ↦ η ≤ gHat₁ i.1).map emb = geFinset gHat₁ η := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_geFinset_iff, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hka⟩ ↦ hka ▸ ha,
          fun hk ↦ ⟨⟨k, hsub_U₀ (mem_geFinset_iff.mpr hk)⟩, hk, rfl⟩⟩
      conv_rhs => rw [← hmap_eq]
      simp only [tailScore_eq_so, Finset.sum_map, emb, Function.Embedding.coeFn_mk]
    rw [hlhs_eq]
    exact hη_min U' hU'_up
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨a₀, ha₀_ge, ha₀_c⟩ := hdisj
    rw [mem_geFinset_iff] at ha₀_ge
    have hU₀_sub : U₀ ⊆ geFinset gHat₁ η := fun b hb ↦
      mem_geFinset_iff.mpr (le_trans ha₀_ge (hgap a₀ ha₀_c b hb).le)
    have hlhs_eq :
        tailScore V (fun _ ↦ 1) (fun i : U₀ ↦ y i.1) η
          (Finset.univ.filter fun i : U₀ ↦ η ≤ gHat₁ i.1) =
        tailScore V (fun _ ↦ 1) y η U₀ := by
      have hmap_eq : (Finset.univ.filter fun i : U₀ ↦ η ≤ gHat₁ i.1).map emb = U₀ := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, _, hka⟩ ↦ hka ▸ a.2,
          fun hk ↦ ⟨⟨k, hk⟩, mem_geFinset_iff.mp (hU₀_sub hk), rfl⟩⟩
      conv_rhs => rw [← hmap_eq]
      simp only [tailScore_eq_so, Finset.sum_map, emb, Function.Embedding.coeFn_mk]
    rw [hlhs_eq]
    have hUc_ne : U₀ᶜ.Nonempty := ⟨a₀, ha₀_c⟩
    have hU₀_ne : U₀.Nonempty := ⟨⟨m, hm⟩, mem_suffixFinset_iff.mpr (le_refl m)⟩
    let a_max : ℝ := U₀ᶜ.sup' hUc_ne gHat₁
    let b_min : ℝ := U₀.inf' hU₀_ne gHat₁
    have ha_lt_bmin : a_max < b_min := by
      rw [Finset.sup'_lt_iff]
      intro a ha
      dsimp only [b_min]
      rw [Finset.lt_inf'_iff]
      exact fun b hb ↦ hgap a ha b hb
    have hIoo_pos : 0 < H₁ (Ioo a_max b_min) := hH₁ a_max b_min ha_lt_bmin
    have hex_r : ∃ r ∈ Ioo a_max b_min,
        ∀ U ∈ inducedUpperSets z, tailScore V (fun _ ↦ 1) y r (geFinset gHat₁ r) ≤
          tailScore V (fun _ ↦ 1) y r U := by
      by_contra hno; push Not at hno
      have hae_not : ∀ᵐ r ∂H₁, r ∉ Ioo a_max b_min := by
        filter_upwards [hae_min] with r hr hr_mem
        obtain ⟨U, hU, hlt⟩ := hno r hr_mem
        exact not_lt_of_ge (hr U hU) hlt
      have hzero : H₁ (Ioo a_max b_min) = 0 := by
        simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using hae_not
      rw [hzero] at hIoo_pos
      exact lt_irrefl 0 hIoo_pos
    obtain ⟨r, hr_mem, hr_min⟩ := hex_r
    have hFr_eq : geFinset gHat₁ r = U₀ := by
      ext k
      simp only [mem_geFinset_iff]
      refine ⟨fun hk ↦ ?_, fun hk ↦ le_trans hr_mem.2.le (Finset.inf'_le gHat₁ hk)⟩
      by_contra hk_not
      have hk_c : k ∈ U₀ᶜ := Finset.mem_compl.mpr hk_not
      linarith [Finset.le_sup' gHat₁ hk_c, hr_mem.1]
    have hr_le : tailScore V (fun _ ↦ 1) y r U₀ ≤ tailScore V (fun _ ↦ 1) y r U' := by
      rw [← hFr_eq]; exact hr_min U' hU'_up
    have hU'_sub : U' ⊆ U₀ := fun k hk ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk
      exact a.2
    have hη_le_r : η ≤ r := le_trans ha₀_ge (le_trans (Finset.le_sup' gHat₁ ha₀_c) hr_mem.1.le)
    have hdiff_r : tailScore V (fun _ ↦ 1) y r (U₀ \ U') ≤ 0 := by
      have hs := Finset.sum_sdiff_eq_sub hU'_sub (f := fun i ↦ (1 : ℝ) * V r (y i))
      simp only [tailScore_eq_so] at hr_le ⊢
      rw [hs]
      linarith
    have hdiff_η : tailScore V (fun _ ↦ 1) y η (U₀ \ U') ≤ 0 := by
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hdiff_r
      simp only [one_mul]
      exact (hV.monotone (y i)) hη_le_r
    have hs := Finset.sum_sdiff_eq_sub hU'_sub (f := fun i ↦ (1 : ℝ) * V η (y i))
    simp only [tailScore_eq_so] at hdiff_η ⊢
    linarith

/-- **Proposition 3.9 (Necessity)**: If `(gHat₁, gHat₂)` is
unrestrictedly simultaneously optimal, then at every downward jump `gHat₂(z_{m-1}) > gHat₂(z_m)`,
the suffix restriction `gHat₁|_{m:n}` minimizes the `L`-loss over all isotonic functions on
`{z_m, ..., z_{n-1}}`. -/
theorem prop_criterion_necessary {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X}
    (hz : StrictMono z) {V : ℝ → ℝ → ℝ} {L : ℝ → ℝ → ℝ} {gHat₁ gHat₂ y : Fin n → ℝ}
    (hsim : IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < n)
    (hjump : gHat₂ ⟨m, hm⟩ < gHat₂ ⟨m - 1, by omega⟩) :
    ∀ g' ∈ isotoneCone (fun i : suffixFinset n m ↦ z i.1),
      ∑ i : suffixFinset n m, L (gHat₁ i.1) (y i.1) ≤
        ∑ i : suffixFinset n m, L (g' i) (y i.1) := by
  intro g' hg'
  obtain ⟨hgHat₁, hgHat₂, _, hopt2⟩ := hsim
  let η : ℝ := (-gHat₂ ⟨m - 1, by omega⟩ + -gHat₂ ⟨m, hm⟩) / 2
  have hη_gt : -gHat₂ ⟨m - 1, by omega⟩ < η := by dsimp only [η]; linarith
  have hη_lt : η < -gHat₂ ⟨m, hm⟩ := by dsimp only [η]; linarith
  have hflt_eq : (Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂ i) = suffixFinset n m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixFinset_iff]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      have hle : i ≤ ⟨m - 1, by omega⟩ := Fin.le_def.mpr (by change i.1 ≤ m - 1; omega)
      have hanti := hgHat₂ (hz.monotone hle)
      linarith
    · have hle : ⟨m, hm⟩ ≤ i := Fin.le_def.mpr hi
      have hanti := hgHat₂ (hz.monotone hle)
      linarith
  let g₁_ext : Fin n → ℝ := fun i ↦
    if hi : m ≤ i.1 then g' ⟨i, mem_suffixFinset_iff.mpr hi⟩
    else g' ⟨⟨m, hm⟩, mem_suffixFinset_iff.mpr (le_refl m)⟩
  have hg₁_ext : g₁_ext ∈ isotoneCone z := by
    intro a b hab
    have hab' : a ≤ b := by
      by_contra hlt'; push Not at hlt'
      exact not_le_of_gt (hz hlt') hab
    dsimp only [g₁_ext]
    split_ifs with ha hb hb
    · exact hg' hab
    · exfalso; exact hb (le_trans ha hab')
    · exact hg' (hz.monotone (Fin.le_def.mpr hb))
    · exact le_rfl
  have hopt := hopt2 η hg₁_ext hgHat₂
  rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail, hflt_eq] at hopt
  have hsum_lhs :
      (∑ i ∈ suffixFinset n m, (L (gHat₁ i) (y i) + η)) =
      (∑ i : suffixFinset n m, L (gHat₁ i.1) (y i.1)) +
        ∑ _i : suffixFinset n m, η := by
    rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
  have hsum_rhs :
      (∑ i ∈ suffixFinset n m, (L (g₁_ext i) (y i) + η)) =
      (∑ i : suffixFinset n m, L (g' i) (y i.1)) +
        ∑ _i : suffixFinset n m, η := by
    rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : m ≤ i.1.1 := mem_suffixFinset_iff.mp i.2
    simp [g₁_ext, hi]
  linarith

/-- **Proposition 3.9 (Necessity for the Extremal Pair)**: If *any*
unrestricted simultaneously optimal pair `(gHat₁, gHat₂)` exists for `L = mixtureIdLoss V H₁`,
then the canonical extremal pair `(gHat₁⁻, gHat₂⁻)` is also unrestrictedly simultaneously optimal
and satisfies the suffix jump criterion at every downward jump of `gHat₂⁻`. -/
theorem prop_criterion_necessary_extremal {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X}
    (hz : StrictMono z) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    (hL : ∀ x₁ y₀ : ℝ, L x₁ y₀ = mixtureIdLoss V H₁ x₁ y₀)
    {gHat₁ gHat₂ y : Fin n → ℝ}
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i)))
    (hsim : IsSimultaneouslyOptimal z V L gHat₁ gHat₂ y) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsSimultaneouslyOptimal z V L gHat₁_minus gHat₂_minus y ∧
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < n),
        gHat₂_minus ⟨m, hm⟩ < gHat₂_minus ⟨m - 1, by omega⟩ →
        gHat₁_minus ⟨m - 1, by omega⟩ = gHat₁_minus ⟨m, hm⟩ →
        ∀ g' ∈ isotoneCone (fun i : suffixFinset n m ↦ z i.1),
          ∑ i : suffixFinset n m, L (gHat₁_minus i.1) (y i.1) ≤
            ∑ i : suffixFinset n m, L (g' i) (y i.1) := by
  intro gHat₁_minus gHat₂_minus
  obtain ⟨hgHat₁, hgHat₂, hopt1, hopt2⟩ := hsim
  have hgHat₁_min := (isElementaryFirstOptimal_iff_isMinOn z hV hH₁ y hbracket).mp hopt1
  have hsim_ext : IsSimultaneouslyOptimal z V L gHat₁_minus gHat₂_minus y := by
    refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket,
      antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _,
      isElementaryFirstOptimal_isotoneIdLower z hV y hbracket,
      fun η {g₁' g₂'} hg₁' hg₂' ↦ ?_⟩
    have hcomp := hopt2 η hg₁' hg₂'
    rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail] at hcomp ⊢
    let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂ i
    have hU_up : U ∈ inducedUpperSets z := by
      rw [mem_inducedUpperSets_iff]
      intro a b ha hab
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ b, ?_⟩
      linarith [hgHat₂ hab]
    have hstep1 := (antitoneLSE_neg_superlevel_isMin z L gHat₁_minus y η).2 U hU_up
    have hU_suf : ∃ m : ℕ, U = suffixFinset n m := by
      by_cases hne : U.Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ i.1)
        refine ⟨U.inf' hne (fun i : Fin n ↦ i.1), ?_⟩
        ext k
        simp only [mem_suffixFinset_iff]
        refine ⟨fun hk ↦ Finset.inf'_le (f := fun i : Fin n ↦ i.1) hk, fun hk ↦ ?_⟩
        have hle : i₀ ≤ k := Fin.le_def.mpr (hi₀_eq ▸ hk)
        exact (mem_inducedUpperSets_iff.mp hU_up) hi₀_mem (hz.monotone hle)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨n, ?_⟩
        ext k
        simp only [hne, Finset.notMem_empty, mem_suffixFinset_iff, false_iff, not_le]
        exact k.2
    obtain ⟨m, hm_eq⟩ := hU_suf
    have hsuf := prop_main_suffix hz hV hH₁ (fun _ ↦ zero_le_one) hbracket hgHat₁_min.1
      (by simpa only [one_mul] using hgHat₁_min.2) m
    simp only [one_mul, ← hL] at hsuf
    have hstep2 :
        ∑ i ∈ U, (L (gHat₁_minus i) (y i) + η) ≤ ∑ i ∈ U, (L (gHat₁ i) (y i) + η) := by
      rw [hm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    linarith
  exact ⟨hsim_ext, fun m hm1 hm hjump _ ↦ prop_criterion_necessary hz hsim_ext hm1 hm hjump⟩

/-- **Proposition 3.9 (Coordinate-Wise Equivalence)**: For strictly
ordered covariates `z_1 < ⋯ < z_n` and `L(x₁, y) = mixtureIdLoss V H₁ x₁ y` with strictly
positive `H₁`, the canonical extremal pair `(gHat₁⁻, gHat₂⁻)` is coordinate-wise simultaneously
optimal (`IsCoordinateSimultaneouslyOptimal`) **if and only if** at every downward jump
`gHat₂⁻(z_{m-1}) > gHat₂⁻(z_m)` with `gHat₁⁻(z_{m-1}) = gHat₁⁻(z_m)`, the suffix restriction
`gHat₁⁻|_{m:n}` minimizes the `L`-loss over `isotoneCone (z|_{m:n})`. -/
theorem prop_criterion_coordinate_iff {n : ℕ} {X : Type*} [Preorder X] {z : Fin n → X}
    (hz : StrictMono z) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    (hL : ∀ x₁ y₀ : ℝ, L x₁ y₀ = mixtureIdLoss V H₁ x₁ y₀)
    (y : Fin n → ℝ)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsCoordinateSimultaneouslyOptimal z V L gHat₁_minus gHat₂_minus y ↔
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < n),
        gHat₂_minus ⟨m, hm⟩ < gHat₂_minus ⟨m - 1, by omega⟩ →
        gHat₁_minus ⟨m - 1, by omega⟩ = gHat₁_minus ⟨m, hm⟩ →
        ∀ g' ∈ isotoneCone (fun i : suffixFinset n m ↦ z i.1),
          ∑ i : suffixFinset n m, L (gHat₁_minus i.1) (y i.1) ≤
            ∑ i : suffixFinset n m, L (g' i) (y i.1) := by
  intro gHat₁_minus gHat₂_minus
  have hg1_iso : gHat₁_minus ∈ isotoneCone z :=
    isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket
  have hg2_anti : gHat₂_minus ∈ antitoneCone z :=
    antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _
  refine ⟨fun ⟨_, _, _, hopt_g1, _⟩ m hm1 hm hjump _ g' hg' ↦ ?_, fun hcrit ↦ ?_⟩
  · let η : ℝ := (-gHat₂_minus ⟨m - 1, by omega⟩ + -gHat₂_minus ⟨m, hm⟩) / 2
    have hη_gt : -gHat₂_minus ⟨m - 1, by omega⟩ < η := by dsimp only [η]; linarith
    have hη_lt : η < -gHat₂_minus ⟨m, hm⟩ := by dsimp only [η]; linarith
    have hflt_eq : (Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂_minus i) = suffixFinset n m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixFinset_iff]
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hlt; push Not at hlt
        have hle : i ≤ ⟨m - 1, by omega⟩ := Fin.le_def.mpr (by change i.1 ≤ m - 1; omega)
        linarith [hg2_anti (hz.monotone hle)]
      · have hle : ⟨m, hm⟩ ≤ i := Fin.le_def.mpr hi
        linarith [hg2_anti (hz.monotone hle)]
    let g₁_ext : Fin n → ℝ := fun i ↦
      if hi : m ≤ i.1 then g' ⟨i, mem_suffixFinset_iff.mpr hi⟩
      else g' ⟨⟨m, hm⟩, mem_suffixFinset_iff.mpr (le_refl m)⟩
    have hg₁_ext : g₁_ext ∈ isotoneCone z := by
      intro a b hab
      have hab' : a ≤ b := by
        by_contra hlt'; push Not at hlt'
        exact not_le_of_gt (hz hlt') hab
      dsimp only [g₁_ext]
      split_ifs with ha hb hb
      · exact hg' hab
      · exfalso; exact hb (le_trans ha hab')
      · exact hg' (hz.monotone (Fin.le_def.mpr hb))
      · exact le_rfl
    have hopt := hopt_g1 η hg₁_ext
    rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail, hflt_eq] at hopt
    have hsum_lhs :
        (∑ i ∈ suffixFinset n m, (L (gHat₁_minus i) (y i) + η)) =
        (∑ i : suffixFinset n m, L (gHat₁_minus i.1) (y i.1)) +
          ∑ _i : suffixFinset n m, η := by
      rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
    have hsum_rhs :
        (∑ i ∈ suffixFinset n m, (L (g₁_ext i) (y i) + η)) =
        (∑ i : suffixFinset n m, L (g' i) (y i.1)) +
          ∑ _i : suffixFinset n m, η := by
      rw [← Finset.sum_coe_sort, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : m ≤ i.1.1 := mem_suffixFinset_iff.mp i.2
      simp [g₁_ext, hi]
    linarith
  · refine ⟨hg1_iso, hg2_anti, isElementaryFirstOptimal_isotoneIdLower z hV y hbracket,
      fun η {g₁'} hg₁' ↦ ?_, fun η {g₂'} hg₂' ↦ ?_⟩
    · rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail]
      let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂_minus i
      have hU_up : U ∈ inducedUpperSets z :=
        (antitoneLSE_neg_superlevel_isMin z L gHat₁_minus y η).1
      by_cases hne : U.Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ i.1)
        let m : ℕ := U.inf' hne (fun i : Fin n ↦ i.1)
        have hm_lt : m < n := by
          change U.inf' hne (fun i : Fin n ↦ i.1) < n
          rw [hi₀_eq]
          exact i₀.2
        have hU_eq :
            (Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂_minus i) = suffixFinset n m := by
          ext k
          simp only [mem_suffixFinset_iff]
          refine ⟨fun hk ↦ Finset.inf'_le (f := fun i : Fin n ↦ i.1) hk, fun hk ↦ ?_⟩
          have hle : i₀ ≤ k := Fin.le_def.mpr (hi₀_eq ▸ hk)
          exact (mem_inducedUpperSets_iff.mp hU_up) hi₀_mem (hz.monotone hle)
        have hsum_m :
            ∑ i : suffixFinset n m, L (gHat₁_minus i.1) (y i.1) ≤
              ∑ i : suffixFinset n m, L (g₁' i.1) (y i.1) := by
          by_cases hm0 : m = 0
          · have huniv : suffixFinset n m = Finset.univ := by
              ext i; simp [mem_suffixFinset_iff, hm0]
            have hmin := (isElementaryFirstOptimal_iff_isMinOn z hV hH₁ y hbracket).mp
              (isElementaryFirstOptimal_isotoneIdLower z hV y hbracket)
            have htot :
                ∑ i, L (gHat₁_minus i) (y i) ≤ ∑ i, L (g₁' i) (y i) := by
              simpa only [← hL, Set.mem_ofPred_eq] using hmin.2 hg₁'
            let e_univ : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
              Equiv.subtypeUnivEquiv (fun x : Fin n ↦ Finset.mem_univ x)
            rw [huniv,
              Fintype.sum_equiv e_univ
                (fun i : ↥(Finset.univ : Finset (Fin n)) ↦ L (gHat₁_minus i.1) (y i.1))
                (fun i : Fin n ↦ L (gHat₁_minus i) (y i)) (fun _ ↦ rfl),
              Fintype.sum_equiv e_univ
                (fun i : ↥(Finset.univ : Finset (Fin n)) ↦ L (g₁' i.1) (y i.1))
                (fun i : Fin n ↦ L (g₁' i) (y i)) (fun _ ↦ rfl)]
            exact htot
          · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
            have hjump2 : gHat₂_minus ⟨m, hm_lt⟩ < gHat₂_minus ⟨m - 1, by omega⟩ := by
              have hi₀_in : ⟨m, hm_lt⟩ ∈ U := by
                have heq : (⟨m, hm_lt⟩ : Fin n) = i₀ := by ext; exact hi₀_eq
                rw [heq]; exact hi₀_mem
              have hprev_not : ⟨m - 1, by omega⟩ ∉ U := by
                intro hmem
                have hle := Finset.inf'_le (f := fun i : Fin n ↦ i.1) hmem
                change m ≤ m - 1 at hle
                omega
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_in
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hprev_not
              linarith
            have hg1_le : gHat₁_minus ⟨m - 1, by omega⟩ ≤ gHat₁_minus ⟨m, hm_lt⟩ :=
              hg1_iso (hz.monotone (Fin.le_def.mpr (by change m - 1 ≤ m; omega)))
            rcases eq_or_lt_of_le hg1_le with heq | hlt
            · exact hcrit m hm1 hm_lt hjump2 heq (fun i : suffixFinset n m ↦ g₁' i.1)
                (fun a b hab ↦ hg₁' hab)
            · have hmin := (isElementaryFirstOptimal_iff_isMinOn z hV hH₁ y hbracket).mp
                (isElementaryFirstOptimal_isotoneIdLower z hV y hbracket)
              have hsuf := cor_opt_suffix hz hV hH₁ hbracket hg1_iso hmin.2 hm1 hm_lt hlt
                (fun i : suffixFinset n m ↦ g₁' i.1) (fun a b hab ↦ hg₁' hab)
              simpa only [← hL] using hsuf
        rw [hU_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hcoe1 : (∑ x ∈ suffixFinset n m, L (gHat₁_minus x) (y x)) =
            ∑ i : suffixFinset n m, L (gHat₁_minus i.1) (y i.1) :=
          (Finset.sum_coe_sort (suffixFinset n m) fun i ↦ L (gHat₁_minus i) (y i)).symm
        have hcoe2 : (∑ x ∈ suffixFinset n m, L (g₁' x) (y x)) =
            ∑ i : suffixFinset n m, L (g₁' i) (y i) :=
          (Finset.sum_coe_sort (suffixFinset n m) fun i ↦ L (g₁' i) (y i)).symm
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hU_empty : (Finset.univ.filter fun i : Fin n ↦ η ≤ -gHat₂_minus i) = ∅ := hne
        simp [hU_empty]
    · rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail]
      let U' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η ≤ -g₂' i
      have hU'_up : U' ∈ inducedUpperSets z := by
        rw [mem_inducedUpperSets_iff]
        intro a b ha hab
        rw [Finset.mem_filter] at ha ⊢
        refine ⟨Finset.mem_univ b, ?_⟩
        linarith [hg₂' hab]
      have hstep1 := (antitoneLSE_neg_superlevel_isMin z L gHat₁_minus y η).2 U' hU'_up
      linarith

/-- **Proposition 3.9 (Restricted Simultaneous Optimality)**: For
strictly ordered covariates `z_1 < ⋯ < z_n` and `L(x₁, y) = mixtureIdLoss V H₁ x₁ y` with
strictly positive `H₁`, when competing `g₁'` in eq. `(eq:elem2)` are restricted to `T`-optimal
isotonic solutions (`IsElementaryFirstOptimal`), the canonical extremal pair `(gHat₁⁻, gHat₂⁻)`
is unconditionally simultaneously optimal (`IsRestrictedSimultaneouslyOptimal`). -/
theorem isRestrictedSimultaneouslyOptimal_extremal {n : ℕ} {X : Type*} [Preorder X]
    {z : Fin n → X} (hz : StrictMono z) {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b))
    (hL : ∀ x₁ y₀ : ℝ, L x₁ y₀ = mixtureIdLoss V H₁ x₁ y₀)
    (y : Fin n → ℝ)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, (1 : ℝ) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, (1 : ℝ) * V b (y i))) :
    let gHat₁_minus := isotoneIdLower z V (fun _ ↦ 1) y
    let gHat₂_minus := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁_minus i) (y i))
    IsRestrictedSimultaneouslyOptimal z V L gHat₁_minus gHat₂_minus y := by
  intro gHat₁_minus gHat₂_minus
  refine ⟨isotoneIdLower_mem_isotoneCone hV (fun _ ↦ zero_le_one) hbracket,
    antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) _,
    isElementaryFirstOptimal_isotoneIdLower z hV y hbracket,
    fun η {g₁' g₂'} hg₁'_opt hg₂'_anti ↦ ?_⟩
  rw [elemBayesScore_sum_eq_tail, elemBayesScore_sum_eq_tail]
  let U' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η ≤ -g₂' i
  have hU'_up : U' ∈ inducedUpperSets z := by
    rw [mem_inducedUpperSets_iff]
    intro a b ha hab
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ b, ?_⟩
    linarith [hg₂'_anti hab]
  have hstep1 := (antitoneLSE_neg_superlevel_isMin z L gHat₁_minus y η).2 U' hU'_up
  have hg₁'_min := (isElementaryFirstOptimal_iff_isMinOn z hV hH₁ y hbracket).mp hg₁'_opt
  have hstep2 :
      ∑ i ∈ U', (L (gHat₁_minus i) (y i) + η) ≤ ∑ i ∈ U', (L (g₁' i) (y i) + η) := by
    have hU'_suf : ∃ m : ℕ, U' = suffixFinset n m := by
      by_cases hne : U'.Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ i.1)
        refine ⟨U'.inf' hne (fun i : Fin n ↦ i.1), ?_⟩
        ext k
        simp only [mem_suffixFinset_iff]
        refine ⟨fun hk ↦ Finset.inf'_le (f := fun i : Fin n ↦ i.1) hk, fun hk ↦ ?_⟩
        have hle : i₀ ≤ k := Fin.le_def.mpr (hi₀_eq ▸ hk)
        exact (mem_inducedUpperSets_iff.mp hU'_up) hi₀_mem (hz.monotone hle)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨n, ?_⟩
        ext k
        simp only [hne, Finset.notMem_empty, mem_suffixFinset_iff, false_iff, not_le]
        exact k.2
    obtain ⟨m, hm_eq⟩ := hU'_suf
    have hsuf := prop_main_suffix hz hV hH₁ (fun _ ↦ zero_le_one) hbracket hg₁'_min.1
      (by simpa only [one_mul] using hg₁'_min.2) m
    simp only [one_mul, ← hL] at hsuf
    rw [hm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hres := le_trans hstep1 hstep2
  change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ η ≤ -gHat₂_minus i),
      (L (gHat₁_minus i) (y i) + η)) - ∑ _i : Fin n, (if η ≤ 0 then η else 0) ≤
    (∑ i ∈ U', (L (g₁' i) (y i) + η)) - ∑ _i : Fin n, (if η ≤ 0 then η else 0)
  linarith

end Papers.arxiv_2106_15369
