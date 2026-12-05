module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2109_09296.ContinuousWelch

/-!
# Discrete and Complex Projective Welch Bounds (`arXiv:2109.09296v1`, §1 & Cor. 2.7–2.8)

Deduction of Welch's classical discrete bounds, the discrete RMS
cross-correlation and frame-potential lower bounds, and the Datta--Howard--Cochran continuous
Welch bound on complex projective space as corollaries of the continuous
Welch bounds.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* `\label{WELCHTHEOREM}`, and Corollary (`CONTINUOUS.tex:324-329`):
  `discrete_welch_sum_bound`, `discrete_firstOrder_welch_sum_bound`,
  `discrete_higherOrder_welch_max_bound`, `discrete_firstOrder_welch_max_bound`.
* Section 1 discrete RMS correlation & frame potential (`CONTINUOUS.tex:125-138`):
  `discreteRmsCorrelation`, `discrete_rms_correlation_ge`, `discreteFramePotential`,
  `discrete_frame_potential_ge`.
* `\label{DATTATHEOREM}` and Corollary (`CONTINUOUS.tex:330-335`):
  `datta_howard_cochran_projective_welch_bound`.

## Formalization Notes

* In `\label{DATTATHEOREM}` (`CONTINUOUS.tex:145-150`), the unit-norm hypothesis
  `IsNormalizedFamily τ` (assumed in Datta--Howard--Cochran 2012 and in the deduction via
  `\label{CONTINUOUSWELCHMAIN}` at `CONTINUOUS.tex:330-335`) is made explicit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_09296

section DiscreteWelch

variable {n d : ℕ}

lemma integrable_count_fin {n : ℕ} (f : Fin n → ℝ) :
    Integrable f (Measure.count : Measure (Fin n)) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp

lemma isContinuousBesselFamily_count_fin (τ : Fin n → EuclideanSpace ℂ (Fin d)) :
    IsContinuousBesselFamily ℂ (Measure.count : Measure (Fin n)) τ := by
  let b : ℝ := (∑ j : Fin n, ‖τ j‖ ^ 2) + 1
  have hb_pos : 0 < b := by
    have : 0 ≤ ∑ j : Fin n, ‖τ j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  refine ⟨b, hb_pos, fun _ ↦ measurable_of_countable _,
    fun _ ↦ integrable_count_fin _, fun h ↦ ?_⟩
  rw [integral_fintype (hf := integrable_count_fin _)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hsum : ∑ j : Fin n, ‖⟪τ j, h⟫_ℂ‖ ^ 2 ≤ (∑ j : Fin n, ‖τ j‖ ^ 2) * ‖h‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (τ j) h
    have hsq : ‖⟪τ j, h⟫_ℂ‖ ^ 2 ≤ (‖τ j‖ * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    linarith [show (‖τ j‖ * ‖h‖) ^ 2 = ‖τ j‖ ^ 2 * ‖h‖ ^ 2 by ring]
  have hnn : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma measureReal_count_fin_univ (n : ℕ) :
    (Measure.count : Measure (Fin n)).real Set.univ = (n : ℝ) := by
  simp [Measure.real]

lemma prod_count_fin_eq_count (n : ℕ) :
    (Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n)) = Measure.count := by
  refine Measure.ext_of_singleton fun p ↦ ?_
  calc ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))) {p}
      = ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n)))
          ({p.1} ×ˢ {p.2}) := by simp
    _ = (Measure.count : Measure (Fin n)) {p.1} * (Measure.count : Measure (Fin n)) {p.2} :=
          Measure.prod_prod _ _
    _ = 1 * 1 := by simp
    _ = (Measure.count : Measure (Fin n × Fin n)) {p} := by simp

lemma measureReal_prod_count_diagonal (n : ℕ) :
    ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real
      (Set.diagonal (Fin n)) = (n : ℝ) := by
  rw [prod_count_fin_eq_count]
  have hdiag :
      Set.diagonal (Fin n) = (Finset.univ.image fun j : Fin n ↦ (j, j) : Set (Fin n × Fin n)) := by
    ext ⟨j, k⟩
    simp [eq_comm]
  rw [hdiag, Measure.real, Measure.count_apply_finset,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_natCast]

lemma measureReal_prod_count_diagonal_compl (n : ℕ) :
    ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real
      (Set.diagonal (Fin n))ᶜ = (n : ℝ) * ((n : ℝ) - 1) := by
  have huniv :
      ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real Set.univ =
        (n : ℝ) * (n : ℝ) := by
    rw [prod_count_fin_eq_count]
    simp [Measure.real]
  have hcompl :
      ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real
          (Set.diagonal (Fin n))ᶜ =
        ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real Set.univ -
          ((Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n))).real
            (Set.diagonal (Fin n)) := by
    rw [← measureReal_add_measureReal_compl
      (μ := (Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n)))
      (s := Set.diagonal (Fin n)) MeasurableSet.of_discrete]
    ring
  rw [hcompl, huniv, measureReal_prod_count_diagonal]
  ring

/-- The off-diagonal `Finset` of pairs `(j, k) : Fin n × Fin n` with `j ≠ k`. -/
def offDiagFinPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2

/-- Definitional equation for `offDiagFinPairs`. -/
theorem offDiagFinPairs_def (n : ℕ) :
    offDiagFinPairs n = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := rfl

/-- Membership characterization for `offDiagFinPairs`. -/
@[simp]
theorem mem_offDiagFinPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagFinPairs n ↔ p.1 ≠ p.2 := by
  simp [offDiagFinPairs]

/-- Decomposition of a double sum over `Fin n × Fin n` into off-diagonal pairs and the diagonal. -/
theorem sum_add_sum_offDiagFinPairs {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin n × Fin n → α) :
    (∑ p ∈ offDiagFinPairs n, f p) + ∑ j : Fin n, f (j, j) =
      ∑ j : Fin n, ∑ k : Fin n, f (j, k) := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n × Fin n)) (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) f
  have hdiag_set :
      Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2) =
        Finset.univ.image (fun j : Fin n ↦ (j, j)) := by
    ext ⟨j, k⟩; simp [eq_comm]
  have hdiag_sum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2), f p =
        ∑ j : Fin n, f (j, j) := by
    rw [hdiag_set, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
  rw [hdiag_sum] at hpart
  exact hpart

lemma offDiagFinPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagFinPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [mem_offDiagFinPairs_iff, Fin.ext_iff]

lemma sSup_offDiagInnerPowSet_eq_sup'_fin (m : ℕ) (τ : Fin n → EuclideanSpace ℂ (Fin d))
    (hn : 2 ≤ n) :
    sSup (offDiagInnerPowSet ℂ m τ) =
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn)
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ (2 * m)) := by
  apply le_antisymm
  · obtain ⟨p₀, hp₀⟩ := offDiagFinPairs_nonempty hn
    refine csSup_le ⟨_, p₀.1, p₀.2, (Finset.mem_filter.mp hp₀).2, rfl⟩ ?_
    rintro r ⟨j, k, hjk, rfl⟩
    exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ (2 * m))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hbdd : BddAbove (offDiagInnerPowSet ℂ m τ) := by
      refine ⟨(offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn)
        (fun q ↦ ‖⟪τ q.1, τ q.2⟫_ℂ‖ ^ (2 * m)), ?_⟩
      rintro r ⟨j, k, hjk, rfl⟩
      exact Finset.le_sup' (fun q : Fin n × Fin n ↦ ‖⟪τ q.1, τ q.2⟫_ℂ‖ ^ (2 * m))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
    exact le_csSup hbdd ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩

/-- **Welch's sum bound** (`\label{WELCHTHEOREM}` & Corollary at `CONTINUOUS.tex:324-329`):
for `n ≥ d` unit vectors `τ₁, ..., τₙ` in `ℂ^d` and every `m : ℕ`,
`n ^ 2 / choose (d + m - 1) m ≤ ∑ j, ∑ k, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m)`. -/
theorem discrete_welch_sum_bound (hd : 1 ≤ d) (hn : d ≤ n) (m : ℕ)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 / (((d + m - 1).choose m : ℕ) : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m) := by
  have _ := hn
  have hpos : 0 < (Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) + m - 1).choose m := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨hge, hprod⟩ := higherOrder_continuous_welch_gram (Measure.count : Measure (Fin n)) m
    (isContinuousBesselFamily_count_fin τ) hnorm hpos
  rw [hprod, measureReal_count_fin_univ, finrank_euclideanSpace_fin] at hge
  have hsum :
      ∫ j : Fin n, ∫ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m) ∂Measure.count ∂Measure.count =
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m) := by
    rw [integral_fintype (hf := integrable_count_fin _)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_fintype (hf := integrable_count_fin _)]
    simp [Measure.real]
  rwa [hsum] at hge

/-- **First-order Welch sum bound**:
for `n ≥ d ≥ 1` unit vectors `τ₁, ..., τₙ` in `ℂ^d`,
`n ^ 2 / d ≤ ∑ j, ∑ k, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2`. -/
theorem discrete_firstOrder_welch_sum_bound (hd : 1 ≤ d) (hn : d ≤ n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 := by
  have h := discrete_welch_sum_bound hd hn 1 hnorm
  simpa using h

/-- **Higher-order Welch maximum bound** (`\label{FIRST123}` & Corollary at
`CONTINUOUS.tex:324-329`): for `n ≥ d ≥ 1` with `2 ≤ n` unit vectors `τ₁, ..., τₙ` in `ℂ^d`,
`(1 / (n - 1)) * (n / choose (d + m - 1) m - 1) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m)`. -/
theorem discrete_higherOrder_welch_max_bound (hd : 1 ≤ d) (hn : d ≤ n) (hn2 : 2 ≤ n) (m : ℕ)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    ((n : ℝ) - 1)⁻¹ * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) ≤
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ (2 * m)) := by
  have _ := hn
  have hpos : 0 < (Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) + m - 1).choose m := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.choose_pos (by omega)
  have hbound := higherOrder_continuous_welch_bound (Measure.count : Measure (Fin n)) m
    (isContinuousBesselFamily_count_fin τ) hnorm hpos MeasurableSet.of_discrete
  rw [measureReal_count_fin_univ, measureReal_prod_count_diagonal,
    measureReal_prod_count_diagonal_compl, finrank_euclideanSpace_fin,
    sSup_offDiagInnerPowSet_eq_sup'_fin m τ hn2] at hbound
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsimp :
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ((n : ℝ) ^ 2 / (((d + m - 1).choose m : ℕ) : ℝ) - (n : ℝ)) =
        ((n : ℝ) - 1)⁻¹ * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    field_simp [hn0, hn1]
  rwa [hsimp] at hbound

/-- **First-order Welch maximum bound**:
for `n ≥ d ≥ 1` with `2 ≤ n` unit vectors `τ₁, ..., τₙ` in `ℂ^d`,
`(n - d) / (d * (n - 1)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_ℂ‖ ^ 2`. -/
theorem discrete_firstOrder_welch_max_bound (hd : 1 ≤ d) (hn : d ≤ n) (hn2 : 2 ≤ n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2) := by
  have h := discrete_higherOrder_welch_max_bound hd hn hn2 1 hnorm
  simp only [Nat.add_sub_cancel, Nat.choose_one_right, mul_one] at h
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hrew :
      ((n : ℝ) - 1)⁻¹ * ((n : ℝ) / (d : ℝ) - 1) =
        ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hd0, hn1]
  rwa [hrew] at h

/-- **Discrete RMS cross correlation** (`CONTINUOUS.tex:126`):
`I_RMS(τ) = ((n * (n - 1))⁻¹ * ∑_{j ≠ k} ‖⟪τ j, τ k⟫_ℂ‖ ^ 2) ^ (1 / 2)`. -/
def discreteRmsCorrelation (τ : Fin n → EuclideanSpace ℂ (Fin d)) : ℝ :=
  Real.sqrt (((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ p ∈ offDiagFinPairs n, ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2)

/-- Definitional equation for `discreteRmsCorrelation`. -/
theorem discreteRmsCorrelation_def (τ : Fin n → EuclideanSpace ℂ (Fin d)) :
    discreteRmsCorrelation τ =
      Real.sqrt (((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ p ∈ offDiagFinPairs n, ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2) := rfl

/-- **Discrete RMS cross-correlation Welch bound** (`CONTINUOUS.tex:130`):
for `n ≥ d ≥ 1` with `2 ≤ n` unit vectors in `ℂ^d`,
`Real.sqrt ((n - d) / (d * (n - 1))) ≤ discreteRmsCorrelation τ`. -/
theorem discrete_rms_correlation_ge (hd : 1 ≤ d) (hn : d ≤ n) (hn2 : 2 ≤ n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) ≤
      discreteRmsCorrelation τ := by
  rw [discreteRmsCorrelation_def]
  refine Real.sqrt_le_sqrt ?_
  have hsum_split :
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 =
        (n : ℝ) + ∑ p ∈ offDiagFinPairs n, ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_product']
    simp only [Finset.univ_product_univ]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
      (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (fun p ↦ ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2)
    have hdiag_set :
        Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2) =
          Finset.univ.image (fun j : Fin n ↦ (j, j)) := by
      ext ⟨j, k⟩
      simp [eq_comm]
    have hdiag_sum :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2),
            ‖⟪τ p.1, τ p.2⟫_ℂ‖ ^ 2 = (n : ℝ) := by
      rw [hdiag_set, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    rw [hdiag_sum] at hpart
    dsimp only [offDiagFinPairs]
    linarith
  have hwelch := discrete_firstOrder_welch_sum_bound hd hn hnorm
  rw [hsum_split] at hwelch
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [le_inv_mul_iff₀ (mul_pos hn_pos hn1_pos)]
  have hmul :
      ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) - 1)) =
        (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) := by
    field_simp [hd_pos.ne', hn1_pos.ne']
  linarith

/-- **Discrete frame potential** (`CONTINUOUS.tex:134`):
`FP(τ) = ∑ j, ∑ k, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2`. -/
def discreteFramePotential (τ : Fin n → EuclideanSpace ℂ (Fin d)) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2

/-- Definitional equation for `discreteFramePotential`. -/
theorem discreteFramePotential_def (τ : Fin n → EuclideanSpace ℂ (Fin d)) :
    discreteFramePotential τ = ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 := rfl

/-- **Discrete frame potential lower bound** (`CONTINUOUS.tex:138`):
for `n ≥ d ≥ 1` unit vectors in `ℂ^d`, `n ^ 2 / d ≤ discreteFramePotential τ`. -/
theorem discrete_frame_potential_ge (hd : 1 ≤ d) (hn : d ≤ n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 / (d : ℝ) ≤ discreteFramePotential τ :=
  discrete_firstOrder_welch_sum_bound hd hn hnorm

end DiscreteWelch

section ProjectiveWelch

/-- **Datta--Howard--Cochran continuous Welch bound on complex projective space**
(`\label{DATTATHEOREM}` & Corollary at `CONTINUOUS.tex:330-335`): for a probability measure `μ` on
`ℙ ℂ (Fin n → ℂ)` and a normalized continuous frame `τ` for a `d`-dimensional subspace `H` of a
complex Hilbert space `H₀` (`d ≥ 1`),
`1 / choose (d + m - 1) m ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℂ‖ ^ (2 * m) ∂μ ∂μ` for every `m : ℕ`. -/
theorem datta_howard_cochran_projective_welch_bound {n d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Projectivization ℂ (Fin n → ℂ))]
    (μ : Measure (Projectivization ℂ (Fin n → ℂ))) [IsProbabilityMeasure μ]
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (H : Submodule ℂ H₀) [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = d)
    {τ : Projectivization ℂ (Fin n → ℂ) → H}
    (hframe : IsWeaklyMeasurableContinuousFrame ℂ μ τ) (hnorm : IsNormalizedFamily τ) (m : ℕ) :
    (1 : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) ≤
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℂ‖ ^ (2 * m) ∂μ ∂μ := by
  have hpos : 0 < (Module.finrank ℂ H + m - 1).choose m := by
    rw [hdim]
    exact Nat.choose_pos (by omega)
  obtain ⟨hge, hprod⟩ := higherOrder_continuous_welch_gram μ m
    hframe.isContinuousBesselFamily hnorm hpos
  rw [hprod, hdim, probReal_univ, one_pow] at hge
  exact hge

end ProjectiveWelch

end Papers.arxiv_2109_09296
