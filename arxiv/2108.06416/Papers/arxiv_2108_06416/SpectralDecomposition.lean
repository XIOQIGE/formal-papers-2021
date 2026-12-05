module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.DichotomySpectrum

import Papers.arxiv_2108_06416.NonuniformStability

/-!
# Spectral Interval Decomposition (`arXiv:2108.06416v8` §2.3)

Formalization of Proposition 3 (`\label{espectro}`) from Section 2.3 of `arXiv:2108.06416v8`
(`main.tex:484–501`):

1. **Right and left spectral gap inclusions**:
   `Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth` (`(ν + δ, +∞) ⊆`
   `dichotomyRankSet A (Fin.last n)` under half nonuniform bounded growth) and
   `Iio_subset_dichotomyRankSet_zero_of_twoSidedBoundedGrowth` (`(-∞, -(ν + δ)) ⊆`
   `dichotomyRankSet A 0` under two-sided nonuniform bounded growth).
2. **Spectral interval decomposition theorems**:
   `prop3_spectral_decomposition_of_halfBoundedGrowth` (exact partition into `∅`, compact
   spectral intervals, or one left-unbounded spectral interval with `m ≤ n` components and
   strictly increasing gap ranks) and `prop3_spectral_decomposition_of_twoSidedBoundedGrowth`
   (nonempty compact union of `1 ≤ m ≤ n` disjoint compact intervals with `P = 0` on
   `(-∞, a 0)` and `P = id` on `(b (m - 1), +∞)`), together with the `n = 2` joint-hypothesis
   witness `prop3_spectral_decomposition_of_twoSidedBoundedGrowth_witness` for `diag(-1, 1)`.

## Main declarations

* `Papers.«arxiv-2108.06416».Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth`,
  `Papers.«arxiv-2108.06416».Iio_subset_dichotomyRankSet_zero_of_twoSidedBoundedGrowth`,
  `Papers.«arxiv-2108.06416».gapIntervalLeftBounded`,
  `Papers.«arxiv-2108.06416».gapIntervalLeftUnbounded`,
  `Papers.«arxiv-2108.06416».prop3_spectral_decomposition_of_halfBoundedGrowth`,
  `Papers.«arxiv-2108.06416».prop3_spectral_decomposition_of_twoSidedBoundedGrowth`,
  `Papers.«arxiv-2108.06416».prop3_spectral_decomposition_of_twoSidedBoundedGrowth_witness`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §2.3, lines 484–501):
  Proposition 3 (`\label{espectro}`, lines 484–497) and spectral intervals/gaps
  (lines 499–501).

## Formalization Notes

* In `arXiv:2108.06416v8` (`main.tex:484–497`), Proposition 3 (`\label{espectro}`) assumes half
  `(M e^{δ s}, ν)`-nonuniform bounded growth and states that `Σ(A)` is a union of `m` intervals
  with `0 < m ≤ n` (`[a₁, b₁]` or `(-∞, b₁]`, together with `[a₂, b₂] ∪ ⋯ ∪ [a_m, b_m]` and
  `-∞ < a₁ ≤ b₁ < ⋯ < a_m ≤ b_m < +∞`).
* Under half nonuniform bounded growth alone,
  `Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth` shows `nonuniformSpectrum A ⊆ Iic (ν + δ)`
  (with `P = id` on `(ν + δ, +∞)`), and `prop3_spectral_decomposition_of_halfBoundedGrowth`
  establishes the exact trichotomy (`m ≤ n` components): `nonuniformSpectrum A = ∅` (`m = 0`), a
  finite union of `1 ≤ m ≤ n` disjoint compact intervals, or `(-∞, b 0]` together with `m - 1`
  disjoint compact intervals. In particular, `0 < m` (`main.tex:487`) need not hold under half
  bounded growth alone (see `prop3_half_bounded_growth_empty_spectrum` in
  `Papers/arxiv-2108.06416/SpectralCharacterization.lean`).
* Under two-sided nonuniform bounded growth (`HasTwoSidedNonuniformBoundedGrowth A`) and
  `0 < n`, `prop3_spectral_decomposition_of_twoSidedBoundedGrowth` guarantees nonemptiness
  (`0 < m ≤ n`), compactness (`⋃ i : Fin m, Icc (a i) (b i)`), trivial left-gap projector `0` on
  `(-∞, a 0)`, and full-rank right-gap projector `id` on `(b (m - 1), +∞)` (whereas half bounded
  growth alone admits a nonzero left-gap projector even when the first spectral interval is
  compact, `prop3_half_bounded_growth_nonzero_first_projector` in
  `SpectralCharacterization.lean`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### Proposition 3 (`\label{espectro}`): Spectral Interval Decomposition -/

section PropositionThree

/-- Under half nonuniform bounded growth, `(ν + δ, +∞)` lies in the full-rank resolvent set
`dichotomyRankSet A (Fin.last n)` (with projector `id`). -/
theorem Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hbnd : HasHalfNonuniformBoundedGrowth A) :
    ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      Ioi (ν + δ) ⊆ dichotomyRankSet A (Fin.last n) ∧
      nonuniformSpectrum A ⊆ Iic (ν + δ) := by
  obtain ⟨M, ν, δ, hM, hν, hδ, hgrowth⟩ := hasHalfNonuniformBoundedGrowth_iff.mp hbnd
  refine ⟨M, ν, δ, hM, hν, hδ, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [mem_Ioi] at hlam
    have hP : HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
        (Ici 0) (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)) M (lam - ν) δ := by
      rw [← isNUESOnWith_iff_hasNUEDOnWith_id, isNUESOnWith_iff]
      refine ⟨Subset.rfl, hM, by linarith, hδ, by linarith, fun t ht s hs hst ↦ ?_⟩
      rw [linEvol_sub_smul_id hA lam ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-lam * (t - s)) * ‖linEvol A t s‖
        _ ≤ Real.exp (-lam * (t - s)) * (M * Real.exp (ν * (t - s) + δ * s)) :=
            mul_le_mul_of_nonneg_left (hgrowth t s hs hst) (Real.exp_nonneg _)
        _ = M * Real.exp (-(lam - ν) * (t - s) + δ * s) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hrk : Module.finrank ℝ (LinearMap.range (ContinuousLinearMap.id ℝ (Euc n)).toLinearMap) =
        (Fin.last n).1 := by
      rw [ContinuousLinearMap.coe_id, LinearMap.range_id, finrank_top,
        finrank_euclideanSpace_fin, Fin.val_last]
    exact mem_dichotomyRankSet_iff.mpr
      ⟨fun _ ↦ ContinuousLinearMap.id ℝ (Euc n), hasNUEDOn_iff.mpr ⟨M, lam - ν, δ, hP⟩, hrk⟩
  · by_contra hnot
    rw [mem_Iic, not_le] at hnot
    have h1 : lam ∈ dichotomyRankSet A (Fin.last n) := by
      have hP : HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
          (Ici 0) (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)) M (lam - ν) δ := by
        rw [← isNUESOnWith_iff_hasNUEDOnWith_id, isNUESOnWith_iff]
        refine ⟨Subset.rfl, hM, by linarith, hδ, by linarith, fun t ht s hs hst ↦ ?_⟩
        rw [linEvol_sub_smul_id hA lam ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-lam * (t - s)) * ‖linEvol A t s‖
          _ ≤ Real.exp (-lam * (t - s)) * (M * Real.exp (ν * (t - s) + δ * s)) :=
              mul_le_mul_of_nonneg_left (hgrowth t s hs hst) (Real.exp_nonneg _)
          _ = M * Real.exp (-(lam - ν) * (t - s) + δ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hrk : Module.finrank ℝ (LinearMap.range (ContinuousLinearMap.id ℝ (Euc n)).toLinearMap) =
          (Fin.last n).1 := by
        rw [ContinuousLinearMap.coe_id, LinearMap.range_id, finrank_top,
          finrank_euclideanSpace_fin, Fin.val_last]
      exact mem_dichotomyRankSet_iff.mpr
        ⟨fun _ ↦ ContinuousLinearMap.id ℝ (Euc n), hasNUEDOn_iff.mpr ⟨M, lam - ν, δ, hP⟩, hrk⟩
    obtain ⟨P, hP, _⟩ := mem_dichotomyRankSet_iff.mp h1
    obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
    exact (mem_nonuniformSpectrum_iff.mp hlam) (admitsNUED_iff.mpr ⟨P, K, α, ε, hP'⟩)

/-- Under two-sided nonuniform bounded growth, `(-∞, -(ν + δ))` lies in the zero-rank resolvent
set `dichotomyRankSet A 0` (with projector `0`). -/
theorem Iio_subset_dichotomyRankSet_zero_of_twoSidedBoundedGrowth {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hbnd : HasTwoSidedNonuniformBoundedGrowth A) :
    ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      Iio (-(ν + δ)) ⊆ dichotomyRankSet A 0 ∧
      nonuniformSpectrum A ⊆ Icc (-(ν + δ)) (ν + δ) := by
  obtain ⟨M, ν, δ, hM, hν, hδ, hgrowth⟩ := hasTwoSidedNonuniformBoundedGrowth_iff.mp hbnd
  have hsub0 : Iio (-(ν + δ)) ⊆ dichotomyRankSet A 0 := fun lam hlam ↦ by
    rw [mem_Iio] at hlam
    have hP : HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
        (Ici 0) (fun _ ↦ (0 : Op n)) M (-lam - ν) δ := by
      refine hasNUEDOnWith_iff.mpr ⟨Subset.rfl, fun _ _ ↦ by simp only [IsIdempotentElem, mul_zero],
        hM, by linarith, hδ, by linarith,
        fun _ _ _ _ ↦ by simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero],
        fun t ht s hs _ ↦ ?_, fun t ht s hs hts ↦ ?_⟩
      · rw [ContinuousLinearMap.comp_zero, norm_zero]
        exact mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _)
      · rw [sub_zero, ContinuousLinearMap.comp_id, linEvol_sub_smul_id hA lam ht hs, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        have habs : |t - s| = s - t := (abs_of_nonpos (sub_nonpos.mpr hts)).trans (neg_sub t s)
        have hgr := hgrowth t s ht hs
        rw [habs] at hgr
        calc Real.exp (-lam * (t - s)) * ‖linEvol A t s‖
          _ ≤ Real.exp (-lam * (t - s)) * (M * Real.exp (ν * (s - t) + δ * s)) :=
              mul_le_mul_of_nonneg_left hgr (Real.exp_nonneg _)
          _ = M * Real.exp (-(-lam - ν) * (s - t) + δ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    exact mem_dichotomyRankSet_iff.mpr
      ⟨fun _ ↦ 0, hasNUEDOn_iff.mpr ⟨M, -lam - ν, δ, hP⟩, by simp⟩
  obtain ⟨M', ν', δ', hM', hν', hδ', _, hsub_ub⟩ :=
    Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth hA hbnd.hasHalfNonuniformBoundedGrowth
  let M₀ := max M M'
  let ν₀ := max ν ν'
  let δ₀ := max δ δ'
  refine ⟨M₀, ν₀, δ₀, le_max_of_le_left hM, le_max_of_le_left hν, le_max_of_le_left hδ,
    fun lam hlam ↦ hsub0 ?_, fun lam hlam ↦ ⟨?_, ?_⟩⟩
  · rw [mem_Iio] at hlam ⊢
    dsimp only [ν₀, δ₀] at hlam
    linarith [le_max_left ν ν', le_max_left δ δ']
  · by_contra hlt
    rw [not_le] at hlt
    have hmem : lam ∈ Iio (-(ν + δ)) := by
      rw [mem_Iio]; dsimp only [ν₀, δ₀] at hlt; linarith [le_max_left ν ν', le_max_left δ δ']
    obtain ⟨P, hP, _⟩ := mem_dichotomyRankSet_iff.mp (hsub0 hmem)
    obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
    exact (mem_nonuniformSpectrum_iff.mp hlam) (admitsNUED_iff.mpr ⟨P, K, α, ε, hP'⟩)
  · have hle := hsub_ub hlam
    rw [mem_Iic] at hle
    dsimp only [ν₀, δ₀]
    linarith [le_max_right ν ν', le_max_right δ δ']

/-- `j`-th spectral gap interval when the first spectral interval is compact `[a 0, b 0]`:
`ρ_0 = (-∞, a 0)`, `ρ_j = (b (j - 1), a j)` for `0 < j < m`, and `ρ_m = (b (m - 1), +∞)`. -/
def gapIntervalLeftBounded (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ)
    (j : Fin (m + 1)) : Set ℝ :=
  if hj0 : j.1 = 0 then Iio (a ⟨0, hm⟩)
  else if hjm : j.1 < m then Ioo (b ⟨j.1 - 1, by omega⟩) (a ⟨j.1, hjm⟩)
  else Ioi (b ⟨m - 1, by omega⟩)

theorem gapIntervalLeftBounded_def (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ)
    (j : Fin (m + 1)) :
    gapIntervalLeftBounded m hm a b j =
      if hj0 : j.1 = 0 then Iio (a ⟨0, hm⟩)
      else if hjm : j.1 < m then Ioo (b ⟨j.1 - 1, by omega⟩) (a ⟨j.1, hjm⟩)
      else Ioi (b ⟨m - 1, by omega⟩) := by rfl

private lemma gapIntervalLeftBounded_zero (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ) :
    gapIntervalLeftBounded m hm a b 0 = Iio (a ⟨0, hm⟩) := by
  rw [gapIntervalLeftBounded_def]
  simp only [Fin.val_zero, ↓reduceDIte]

private lemma gapIntervalLeftBounded_mid {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    {j : Fin (m + 1)} (hj0 : j.1 ≠ 0) (hjm : j.1 < m) :
    gapIntervalLeftBounded m hm a b j = Ioo (b ⟨j.1 - 1, by omega⟩) (a ⟨j.1, hjm⟩) := by
  rw [gapIntervalLeftBounded_def]
  simp only [hj0, ↓reduceDIte, hjm]

private lemma gapIntervalLeftBounded_ge {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    {j : Fin (m + 1)} (hjm : ¬ j.1 < m) :
    gapIntervalLeftBounded m hm a b j = Ioi (b ⟨m - 1, by omega⟩) := by
  rw [gapIntervalLeftBounded_def]
  have hj0 : j.1 ≠ 0 := by omega
  simp only [hj0, ↓reduceDIte, hjm]

/-- `j`-th spectral gap interval to the right of `(-∞, b 0]` when the first spectral interval is
unbounded below: `ρ_j = (b j, a (j + 1))` for `j + 1 < m`, and `ρ_{m - 1} = (b (m - 1), +∞)`. -/
def gapIntervalLeftUnbounded (m : ℕ) (_hm : 0 < m) (a b : Fin m → ℝ)
    (j : Fin m) : Set ℝ :=
  if hjm : j.1 + 1 < m then Ioo (b j) (a ⟨j.1 + 1, hjm⟩)
  else Ioi (b j)

theorem gapIntervalLeftUnbounded_def (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ)
    (j : Fin m) :
    gapIntervalLeftUnbounded m hm a b j =
      if hjm : j.1 + 1 < m then Ioo (b j) (a ⟨j.1 + 1, hjm⟩)
      else Ioi (b j) := by rfl

private lemma gapIntervalLeftUnbounded_lt {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    {j : Fin m} (hjm : j.1 + 1 < m) :
    gapIntervalLeftUnbounded m hm a b j = Ioo (b j) (a ⟨j.1 + 1, hjm⟩) := by
  rw [gapIntervalLeftUnbounded_def]
  simp only [hjm, ↓reduceDIte]

private lemma gapIntervalLeftUnbounded_ge {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    {j : Fin m} (hjm : ¬ j.1 + 1 < m) :
    gapIntervalLeftUnbounded m hm a b j = Ioi (b j) := by
  rw [gapIntervalLeftUnbounded_def]
  simp only [hjm, ↓reduceDIte]

private lemma open_ordConnected_eq_Ioo {U : Set ℝ} (hopen : IsOpen U) (hord : U.OrdConnected)
    (hne : U.Nonempty) (hbdd_below : BddBelow U) (hbdd_above : BddAbove U) :
    U = Ioo (sInf U) (sSup U) := by
  ext z
  simp only [mem_Ioo]
  constructor
  · intro hz
    refine ⟨lt_of_le_of_ne (csInf_le hbdd_below hz) fun heq ↦ ?_,
      lt_of_le_of_ne (le_csSup hbdd_above hz) fun heq ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (sInf U) (heq ▸ hz)
      have hmem : sInf U - δ / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith)
      linarith [csInf_le hbdd_below hmem]
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (sSup U) (heq ▸ hz)
      have hmem : sSup U + δ / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith)
      linarith [le_csSup hbdd_above hmem]
  · rintro ⟨hz1, hz2⟩
    obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hne hz1
    obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hne hz2
    exact hord.out hx hy ⟨hxz.le, hzy.le⟩

private lemma open_ordConnected_eq_Iio {U : Set ℝ} (hopen : IsOpen U) (hord : U.OrdConnected)
    (hne : U.Nonempty) (hnot_below : ¬ BddBelow U) (hbdd_above : BddAbove U) :
    U = Iio (sSup U) := by
  ext z
  simp only [mem_Iio]
  constructor
  · intro hz
    refine lt_of_le_of_ne (le_csSup hbdd_above hz) fun heq ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (sSup U) (heq ▸ hz)
    have hmem : sSup U + δ / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    linarith [le_csSup hbdd_above hmem]
  · intro hz
    rw [not_bddBelow_iff] at hnot_below
    obtain ⟨x, hx, hxz⟩ := hnot_below z
    obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hne hz
    exact hord.out hx hy ⟨hxz.le, hzy.le⟩

private lemma open_ordConnected_eq_Ioi {U : Set ℝ} (hopen : IsOpen U) (hord : U.OrdConnected)
    (hne : U.Nonempty) (hbdd_below : BddBelow U) {M_ub : ℝ} (hub : Ioi M_ub ⊆ U) :
    U = Ioi (sInf U) := by
  ext z
  simp only [mem_Ioi]
  constructor
  · intro hz
    refine lt_of_le_of_ne (csInf_le hbdd_below hz) fun heq ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (sInf U) (heq ▸ hz)
    have hmem : sInf U - δ / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ)]
      linarith)
    linarith [csInf_le hbdd_below hmem]
  · intro hz
    obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hne hz
    let y := max z M_ub + 1
    have hy : y ∈ U := hub (by dsimp only [y]; rw [mem_Ioi]; linarith [le_max_right z M_ub])
    exact hord.out hx hy ⟨hxz.le, by dsimp only [y]; linarith [le_max_left z M_ub]⟩

private lemma open_ordConnected_eq_univ {U : Set ℝ} (hord : U.OrdConnected)
    (hnot_below : ¬ BddBelow U) {M_ub : ℝ} (hub : Ioi M_ub ⊆ U) :
    U = univ := by
  ext z
  simp only [mem_univ, iff_true]
  rw [not_bddBelow_iff] at hnot_below
  obtain ⟨x, hx, hxz⟩ := hnot_below z
  let y := max z M_ub + 1
  have hy : y ∈ U := hub (by dsimp only [y]; rw [mem_Ioi]; linarith [le_max_right z M_ub])
  exact hord.out hx hy ⟨hxz.le, by dsimp only [y]; linarith [le_max_left z M_ub]⟩

private lemma nat_chain_f_le {N : ℕ} (f g : ℕ → ℝ)
    (hfg : ∀ i < N, f i ≤ g i)
    (hgf : ∀ i, i + 1 < N → g i < f (i + 1)) :
    ∀ {p q : ℕ}, p ≤ q → q < N → f p ≤ f q := by
  intro p q hpq hqN
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hkN : k < N := Nat.lt_of_succ_lt hqN
    exact (ih hkN).trans ((hfg k hkN).trans (hgf k hqN).le)

private lemma nat_chain_g_le {N : ℕ} (f g : ℕ → ℝ)
    (hfg : ∀ i < N, f i ≤ g i)
    (hgf : ∀ i, i + 1 < N → g i < f (i + 1)) :
    ∀ {p q : ℕ}, p ≤ q → q < N → g p ≤ g q := by
  intro p q hpq hqN
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hkN : k < N := Nat.lt_of_succ_lt hqN
    exact (ih hkN).trans ((hgf k hqN).le.trans (hfg (k + 1) hqN))

private lemma spectrum_eq_leftUnbounded_of_gaps (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ)
    (hba : ∀ i : Fin (m - 1), b ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩)
    (hab : ∀ i : Fin (m - 1), a ⟨i.1 + 1, by omega⟩ ≤ b ⟨i.1 + 1, by omega⟩) :
    (⋃ j : Fin m, gapIntervalLeftUnbounded m hm a b j)ᶜ =
      Iic (b ⟨0, hm⟩) ∪
        (⋃ i : Fin (m - 1), Icc (a ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 1, by omega⟩)) := by
  let f : ℕ → ℝ := fun k ↦ if hk : k = 0 then b ⟨0, hm⟩ else if hkm : k < m then a ⟨k, hkm⟩ else 0
  let g : ℕ → ℝ := fun k ↦ if hkm : k < m then b ⟨k, hkm⟩ else 0
  have hfg : ∀ i < m, f i ≤ g i := fun i hi ↦ by
    dsimp only [f, g]
    by_cases hi0 : i = 0
    · subst hi0; simp [hi]
    · simp only [hi0, ↓reduceDIte, hi]
      have h := hab ⟨i - 1, by omega⟩
      have h1 : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      rwa [h1] at h
  have hgf : ∀ i, i + 1 < m → g i < f (i + 1) := fun i hi ↦ by
    dsimp only [f, g]
    have hi0 : i + 1 ≠ 0 := by omega
    have hil : i < m := by omega
    simp only [hil, ↓reduceDIte, hi0, hi]
    exact hba ⟨i, by omega⟩
  have hb_mono : ∀ {p q : Fin m}, p ≤ q → b p ≤ b q := fun {p q} hpq ↦ by
    have hle := nat_chain_g_le f g hfg hgf hpq q.isLt
    dsimp only [g] at hle
    simpa only [p.isLt, ↓reduceDIte, q.isLt] using hle
  have ha_mono : ∀ {p q : Fin m}, 0 < p.1 → p ≤ q → a p ≤ a q := fun {p q} hp0 hpq ↦ by
    have hle := nat_chain_f_le f g hfg hgf hpq q.isLt
    have hq0 : q.1 ≠ 0 := by omega
    dsimp only [f] at hle
    simpa only [hp0.ne', ↓reduceDIte, p.isLt, hq0, q.isLt] using hle
  ext z
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_union, mem_Iic, mem_Icc]
  constructor
  · intro hall
    by_cases hz0 : z ≤ b ⟨0, hm⟩
    · exact Or.inl hz0
    · right
      push Not at hz0
      have h0 := hall ⟨0, hm⟩
      by_cases h1m : 1 < m
      · have h0_lt : (⟨0, hm⟩ : Fin m).1 + 1 < m := by simp [h1m]
        rw [gapIntervalLeftUnbounded_lt hm a b h0_lt, mem_Ioo, not_and_or, not_lt] at h0
        have h0_eq : (⟨(⟨0, hm⟩ : Fin m).1 + 1, h0_lt⟩ : Fin m) = ⟨1, h1m⟩ := Fin.ext rfl
        have ha1_le : a ⟨1, h1m⟩ ≤ z := h0_eq ▸ not_lt.mp (h0.resolve_left (not_le.mpr hz0))
        let S_idx : Finset (Fin (m - 1)) :=
          Finset.univ.filter fun i ↦ a ⟨i.1 + 1, by omega⟩ ≤ z
        have hS_ne : S_idx.Nonempty := ⟨⟨0, by omega⟩, by simp [S_idx, ha1_le]⟩
        let imax := S_idx.max' hS_ne
        have himax_lt : imax.1 < m - 1 := imax.isLt
        have himax_mem := Finset.max'_mem S_idx hS_ne
        simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at himax_mem
        refine ⟨imax, himax_mem, ?_⟩
        have hnext := hall ⟨imax.1 + 1, by omega⟩
        by_cases hnext_lt : (⟨imax.1 + 1, by omega⟩ : Fin m).1 + 1 < m
        · rw [gapIntervalLeftUnbounded_lt hm a b hnext_lt, mem_Ioo, not_and_or, not_lt] at hnext
          rcases hnext with hle | hge
          · exact hle
          · exfalso
            dsimp only at hnext_lt
            let inext : Fin (m - 1) := ⟨imax.1 + 1, by omega⟩
            have hge' : a ⟨inext.1 + 1, by omega⟩ ≤ z := not_lt.mp hge
            have hinext_mem : inext ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge'⟩
            have hle_max := Finset.le_max' S_idx inext hinext_mem
            simp only [inext, Fin.le_iff_val_le_val] at hle_max
            omega
        · rw [gapIntervalLeftUnbounded_ge hm a b hnext_lt, mem_Ioi, not_lt] at hnext
          exact hnext
      · have h0_ge : ¬ ((⟨0, hm⟩ : Fin m).1 + 1 < m) := by dsimp; omega
        rw [gapIntervalLeftUnbounded_ge hm a b h0_ge, mem_Ioi, not_lt] at h0
        exact absurd hz0 h0.not_gt
  · rintro (hz0 | ⟨i, hai, hbi⟩) j
    · by_cases hjm : j.1 + 1 < m
      · rw [gapIntervalLeftUnbounded_lt hm a b hjm, mem_Ioo, not_and_or, not_lt]
        exact Or.inl (hz0.trans (hb_mono (Nat.zero_le j.1)))
      · rw [gapIntervalLeftUnbounded_ge hm a b hjm, mem_Ioi, not_lt]
        exact hz0.trans (hb_mono (Nat.zero_le j.1))
    · by_cases hjm : j.1 + 1 < m
      · rw [gapIntervalLeftUnbounded_lt hm a b hjm, mem_Ioo, not_and_or, not_lt]
        by_cases hji : j.1 ≤ i.1
        · have hle_idx : (⟨j.1 + 1, hjm⟩ : Fin m) ≤ ⟨i.1 + 1, by omega⟩ := by
            change j.1 + 1 ≤ i.1 + 1; omega
          exact Or.inr (not_lt.mpr ((ha_mono (by dsimp; omega) hle_idx).trans hai))
        · have hle_idx : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ j := by
            change i.1 + 1 ≤ j.1; omega
          exact Or.inl (hbi.trans (hb_mono hle_idx))
      · rw [gapIntervalLeftUnbounded_ge hm a b hjm, mem_Ioi, not_lt]
        have hi_lt : i.1 + 1 ≤ j.1 := by have := i.isLt; have := j.isLt; omega
        exact hbi.trans (hb_mono hi_lt)

private lemma spectrum_eq_leftBounded_of_gaps (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ)
    (hab : ∀ i : Fin m, a i ≤ b i)
    (hba : ∀ i : Fin m, (h : i.1 + 1 < m) → b i < a ⟨i.1 + 1, h⟩) :
    (⋃ j : Fin (m + 1), gapIntervalLeftBounded m hm a b j)ᶜ = ⋃ i : Fin m, Icc (a i) (b i) := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < m then a ⟨k, hk⟩ else 0
  let g : ℕ → ℝ := fun k ↦ if hk : k < m then b ⟨k, hk⟩ else 0
  have hfg : ∀ i < m, f i ≤ g i := fun i hi ↦ by
    dsimp only [f, g]; simp only [hi, ↓reduceDIte]; exact hab ⟨i, hi⟩
  have hgf : ∀ i, i + 1 < m → g i < f (i + 1) := fun i hi ↦ by
    dsimp only [f, g]; have hil : i < m := by omega
    simp only [hil, ↓reduceDIte, hi]; exact hba ⟨i, hil⟩ hi
  have ha_mono : ∀ {p q : Fin m}, p ≤ q → a p ≤ a q := fun {p q} hpq ↦ by
    have hle := nat_chain_f_le f g hfg hgf hpq q.isLt
    dsimp only [f] at hle
    simpa only [p.isLt, ↓reduceDIte, q.isLt] using hle
  have hb_mono : ∀ {p q : Fin m}, p ≤ q → b p ≤ b q := fun {p q} hpq ↦ by
    have hle := nat_chain_g_le f g hfg hgf hpq q.isLt
    dsimp only [g] at hle
    simpa only [p.isLt, ↓reduceDIte, q.isLt] using hle
  ext z
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_Icc]
  constructor
  · intro hall
    have h0 := hall 0
    rw [gapIntervalLeftBounded_zero, mem_Iio, not_lt] at h0
    let S_idx : Finset (Fin m) := Finset.univ.filter fun i ↦ a i ≤ z
    have hS_ne : S_idx.Nonempty := ⟨⟨0, hm⟩, by simp [S_idx, h0]⟩
    let imax := S_idx.max' hS_ne
    have himax_mem := Finset.max'_mem S_idx hS_ne
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at himax_mem
    refine ⟨imax, himax_mem, ?_⟩
    have hnext := hall ⟨imax.1 + 1, by omega⟩
    by_cases hnext_lt : (⟨imax.1 + 1, by omega⟩ : Fin (m + 1)).1 < m
    · have hj0 : (⟨imax.1 + 1, by omega⟩ : Fin (m + 1)).1 ≠ 0 := by dsimp; omega
      rw [gapIntervalLeftBounded_mid hm a b hj0 hnext_lt, mem_Ioo, not_and_or, not_lt] at hnext
      rcases hnext with hle | hge
      · have him : (⟨(⟨imax.1 + 1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin m) = imax :=
          Fin.ext rfl
        rwa [him] at hle
      · exfalso
        dsimp only at hnext_lt
        let inext : Fin m := ⟨imax.1 + 1, hnext_lt⟩
        have hge' : a inext ≤ z := not_lt.mp hge
        have hinext_mem : inext ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge'⟩
        have hle_max := Finset.le_max' S_idx inext hinext_mem
        simp only [inext, Fin.le_iff_val_le_val] at hle_max
        omega
    · rw [gapIntervalLeftBounded_ge hm a b hnext_lt, mem_Ioi, not_lt] at hnext
      have heq_idx : (⟨m - 1, by omega⟩ : Fin m) = imax := by
        have := imax.isLt; dsimp only at hnext_lt; exact Fin.ext (by dsimp; omega)
      rwa [heq_idx] at hnext
  · rintro ⟨i, hai, hbi⟩ j
    by_cases hj0 : j.1 = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj, gapIntervalLeftBounded_zero, mem_Iio, not_lt]
      exact (ha_mono (Nat.zero_le i.1)).trans hai
    · by_cases hjm : j.1 < m
      · rw [gapIntervalLeftBounded_mid hm a b hj0 hjm, mem_Ioo, not_and_or, not_lt]
        by_cases hji : j.1 ≤ i.1
        · have hle_idx : (⟨j.1, hjm⟩ : Fin m) ≤ i := by change j.1 ≤ i.1; omega
          exact Or.inr (not_lt.mpr ((ha_mono hle_idx).trans hai))
        · have hle_idx : i ≤ (⟨j.1 - 1, by omega⟩ : Fin m) := by change i.1 ≤ j.1 - 1; omega
          exact Or.inl (hbi.trans (hb_mono hle_idx))
      · rw [gapIntervalLeftBounded_ge hm a b hjm, mem_Ioi, not_lt]
        have him : i.1 ≤ m - 1 := by have := i.isLt; omega
        exact hbi.trans (hb_mono him)

private lemma prop3_leftUnbounded_case {n m : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hm : 0 < m) (_hm_le : m ≤ n + 1) (M_ub : ℝ)
    (hub_last : Ioi M_ub ⊆ dichotomyRankSet A (Fin.last n))
    (κ : Fin m ↪o Fin (n + 1))
    (hκ_ne : ∀ i : Fin m, (dichotomyRankSet A (κ i)).Nonempty)
    (hκ_last : κ ⟨m - 1, by omega⟩ = Fin.last n)
    (hspec_compl : nonuniformSpectrum A = (⋃ i : Fin m, dichotomyRankSet A (κ i))ᶜ)
    (hbdd_above : ∀ i : Fin m, i.1 + 1 < m → BddAbove (dichotomyRankSet A (κ i)))
    (hbdd_below_pos : ∀ i : Fin m, 0 < i.1 → BddBelow (dichotomyRankSet A (κ i)))
    (hsup_le_inf : ∀ i : Fin m, (hi : i.1 + 1 < m) →
      sSup (dichotomyRankSet A (κ i)) ≤ sInf (dichotomyRankSet A (κ ⟨i.1 + 1, hi⟩)))
    (h_id_last : ∀ lam ∈ dichotomyRankSet A (Fin.last n),
      HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
        (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)))
    (hbb0 : BddBelow (dichotomyRankSet A (κ ⟨0, hm⟩))) :
    ∃ (m' : ℕ) (hm' : 0 < m') (_ : m' ≤ n) (a b : Fin m' → ℝ)
      (r : Fin m' → Fin (n + 1)),
      nonuniformSpectrum A =
        Iic (b ⟨0, hm'⟩) ∪
          (⋃ i : Fin (m' - 1), Icc (a ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 1, by omega⟩)) ∧
      (∀ i : Fin (m' - 1), b ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩) ∧
      (∀ i : Fin (m' - 1), a ⟨i.1 + 1, by omega⟩ ≤ b ⟨i.1 + 1, by omega⟩) ∧
      StrictMono r ∧ r ⟨m' - 1, by omega⟩ = Fin.last n ∧
      (∀ j : Fin m', gapIntervalLeftUnbounded m' hm' a b j = dichotomyRankSet A (r j)) ∧
      (∀ lam ∈ gapIntervalLeftUnbounded m' hm' a b ⟨m' - 1, by omega⟩,
        HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
          (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))) ∧
      (∀ i : Fin (m' - 1),
        ∀ lam₁ ∈ gapIntervalLeftUnbounded m' hm' a b ⟨i.1, by omega⟩,
        ∀ lam₂ ∈ gapIntervalLeftUnbounded m' hm' a b ⟨i.1 + 1, by omega⟩,
        ∀ P₁ P₂ : ℝ → Op n,
        HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) P₁ →
        HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) P₂ →
        Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
          Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hκ0_pos : 0 < (κ i₀).1 := by
    by_contra h0
    have hκ0_eq : κ i₀ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    obtain ⟨x₀, hx₀⟩ := hκ_ne i₀
    rw [hκ0_eq] at hx₀
    obtain ⟨lb, hlb⟩ := hbb0
    rw [hκ0_eq] at hlb
    have hmem : lb - 1 ∈ dichotomyRankSet A 0 :=
      lowerSet_dichotomyRankSet_zero hA (by linarith [hlb hx₀]) hx₀
    linarith [hlb hmem]
  have hm_le_n : m ≤ n := by
    have hinj : Function.Injective (fun i : Fin m ↦ (κ i).1) :=
      fun _ _ h ↦ κ.injective (Fin.ext h)
    have hsub : Finset.image (fun i : Fin m ↦ (κ i).1) Finset.univ ⊆ Finset.Icc 1 n := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.lt_succ_iff.mp (κ i).2⟩
      have hle : (κ i₀).1 ≤ (κ i).1 := κ.monotone (by simp [i₀, Fin.le_iff_val_le_val])
      omega
    calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
      _ = (Finset.image (fun i : Fin m ↦ (κ i).1) Finset.univ).card :=
          (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by simp
  let a : Fin m → ℝ := fun i ↦
    if hi : i.1 = 0 then 0 else sSup (dichotomyRankSet A (κ ⟨i.1 - 1, by omega⟩))
  let b : Fin m → ℝ := fun i ↦ sInf (dichotomyRankSet A (κ i))
  have ha_succ : ∀ {k : ℕ} (hk : k + 1 < m),
      a ⟨k + 1, hk⟩ = sSup (dichotomyRankSet A (κ ⟨k, Nat.lt_of_succ_lt hk⟩)) := fun {k} hk ↦ by
    dsimp only [a]
    have hne : (⟨k + 1, hk⟩ : Fin m).1 ≠ 0 := by dsimp; omega
    simp only [hne, ↓reduceDIte]
    congr 3
  have hgap_eq : ∀ j : Fin m, gapIntervalLeftUnbounded m hm a b j = dichotomyRankSet A (κ j) := by
    intro j
    by_cases hjm : j.1 + 1 < m
    · rw [gapIntervalLeftUnbounded_lt hm a b hjm, ha_succ hjm]
      have hcongr : (⟨j.1, Nat.lt_of_succ_lt hjm⟩ : Fin m) = j := Fin.ext rfl
      rw [hcongr]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = i₀ := Fin.ext hj0
        rw [hj_eq]
        exact (open_ordConnected_eq_Ioo (isOpen_dichotomyRankSet hA _)
          (ordConnected_dichotomyRankSet hA _) (hκ_ne i₀) hbb0 (hbdd_above i₀ (by omega))).symm
      · exact (open_ordConnected_eq_Ioo (isOpen_dichotomyRankSet hA _)
          (ordConnected_dichotomyRankSet hA _) (hκ_ne j) (hbdd_below_pos j (by omega))
          (hbdd_above j hjm)).symm
    · have hj_val : j.1 = m - 1 := by have := j.isLt; omega
      have hj_last : j = ⟨m - 1, by omega⟩ := Fin.ext hj_val
      rw [gapIntervalLeftUnbounded_ge hm a b hjm, hj_last]
      have hbb_j : BddBelow (dichotomyRankSet A (κ ⟨m - 1, by omega⟩)) := by
        by_cases hm1 : m = 1
        · have : (⟨m - 1, by omega⟩ : Fin m) = i₀ := Fin.ext (by simp [i₀, hm1])
          rw [this]; exact hbb0
        · exact hbdd_below_pos _ (by dsimp; omega)
      exact (open_ordConnected_eq_Ioi (isOpen_dichotomyRankSet hA _)
        (ordConnected_dichotomyRankSet hA _) (hκ_ne _) hbb_j (hκ_last ▸ hub_last)).symm
  have hba : ∀ i : Fin (m - 1), b ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have hi := i.isLt
    have hi_lt : i.1 < m := by omega
    have hi1_lt : (⟨i.1, hi_lt⟩ : Fin m).1 + 1 < m := by dsimp; omega
    obtain ⟨z, hz⟩ := hκ_ne ⟨i.1, hi_lt⟩
    have hmem : z ∈ gapIntervalLeftUnbounded m hm a b ⟨i.1, hi_lt⟩ :=
      (hgap_eq ⟨i.1, hi_lt⟩).symm ▸ hz
    rw [gapIntervalLeftUnbounded_lt hm a b hi1_lt] at hmem
    exact hmem.1.trans hmem.2
  have hab : ∀ i : Fin (m - 1), a ⟨i.1 + 1, by omega⟩ ≤ b ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have hi := i.isLt
    have hi1_lt : i.1 + 1 < m := by omega
    rw [ha_succ hi1_lt]
    exact hsup_le_inf ⟨i.1, by omega⟩ hi1_lt
  have hspec_eq : nonuniformSpectrum A =
      Iic (b ⟨0, hm⟩) ∪
        (⋃ i : Fin (m - 1), Icc (a ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 1, by omega⟩)) := by
    rw [hspec_compl]
    have hu : (⋃ j : Fin m, dichotomyRankSet A (κ j)) =
        ⋃ j : Fin m, gapIntervalLeftUnbounded m hm a b j :=
      iUnion_congr fun j ↦ (hgap_eq j).symm
    rw [hu]
    exact spectrum_eq_leftUnbounded_of_gaps m hm a b hba hab
  refine ⟨m, hm, hm_le_n, a, b, κ, hspec_eq, hba, hab, κ.strictMono, hκ_last, hgap_eq,
    fun lam hlam ↦ h_id_last lam (hκ_last ▸ (hgap_eq ⟨m - 1, by omega⟩ ▸ hlam)),
    fun i lam₁ hlam₁ lam₂ hlam₂ P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  have h1 : lam₁ ∈ dichotomyRankSet A (κ ⟨i.1, by omega⟩) := by
    rw [← hgap_eq ⟨i.1, by omega⟩]; exact hlam₁
  have h2 : lam₂ ∈ dichotomyRankSet A (κ ⟨i.1 + 1, by omega⟩) := by
    rw [← hgap_eq ⟨i.1 + 1, by omega⟩]; exact hlam₂
  obtain ⟨P₁', hP₁', hrk₁'⟩ := mem_dichotomyRankSet_iff.mp h1
  obtain ⟨P₂', hP₂', hrk₂'⟩ := mem_dichotomyRankSet_iff.mp h2
  rw [finrank_range_eq_of_hasNUEDOn_same hA (hasNUEDOn_iff.mpr (hasNUED_iff.mp hP₁)) hP₁', hrk₁',
    finrank_range_eq_of_hasNUEDOn_same hA (hasNUEDOn_iff.mpr (hasNUED_iff.mp hP₂)) hP₂', hrk₂']
  exact κ.strictMono (by simp [Fin.lt_def])

private lemma prop3_leftBounded_case {n r_cnt m : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hm : 0 < m) (hr_eq : m + 1 = r_cnt) (hr_le : r_cnt ≤ n + 1) (M_ub : ℝ)
    (hub_last : Ioi M_ub ⊆ dichotomyRankSet A (Fin.last n))
    (κ : Fin r_cnt ↪o Fin (n + 1))
    (hκ_ne : ∀ i : Fin r_cnt, (dichotomyRankSet A (κ i)).Nonempty)
    (hκ_last : κ ⟨r_cnt - 1, by omega⟩ = Fin.last n)
    (hspec_compl : nonuniformSpectrum A = (⋃ i : Fin r_cnt, dichotomyRankSet A (κ i))ᶜ)
    (hbdd_above : ∀ i : Fin r_cnt, i.1 + 1 < r_cnt → BddAbove (dichotomyRankSet A (κ i)))
    (hbdd_below_pos : ∀ i : Fin r_cnt, 0 < i.1 → BddBelow (dichotomyRankSet A (κ i)))
    (hsup_le_inf : ∀ i : Fin r_cnt, (hi : i.1 + 1 < r_cnt) →
      sSup (dichotomyRankSet A (κ i)) ≤ sInf (dichotomyRankSet A (κ ⟨i.1 + 1, hi⟩)))
    (h_id_last : ∀ lam ∈ dichotomyRankSet A (Fin.last n),
      HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
        (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)))
    (hnbb0 : ¬ BddBelow (dichotomyRankSet A (κ ⟨0, by omega⟩))) :
    ∃ (m' : ℕ) (hm' : 0 < m') (_ : m' ≤ n) (a b : Fin m' → ℝ)
      (r : Fin (m' + 1) → Fin (n + 1)),
      nonuniformSpectrum A = (⋃ i : Fin m', Icc (a i) (b i)) ∧
      (∀ i : Fin m', a i ≤ b i) ∧
      (∀ i : Fin m', (h : i.1 + 1 < m') → b i < a ⟨i.1 + 1, h⟩) ∧
      StrictMono r ∧ r (Fin.last m') = Fin.last n ∧
      (∀ j : Fin (m' + 1), gapIntervalLeftBounded m' hm' a b j = dichotomyRankSet A (r j)) ∧
      (∀ lam ∈ gapIntervalLeftBounded m' hm' a b (Fin.last m'),
        HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
          (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))) ∧
      (∀ i : Fin m',
        ∀ lam₁ ∈ gapIntervalLeftBounded m' hm' a b i.castSucc,
        ∀ lam₂ ∈ gapIntervalLeftBounded m' hm' a b i.succ,
        ∀ P₁ P₂ : ℝ → Op n,
        HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) P₁ →
        HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) P₂ →
        Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
          Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap)) := by
  have hm_le : m ≤ n := by omega
  let a : Fin m → ℝ := fun i ↦ sSup (dichotomyRankSet A (κ ⟨i.1, by omega⟩))
  let b : Fin m → ℝ := fun i ↦ sInf (dichotomyRankSet A (κ ⟨i.1 + 1, by omega⟩))
  have hab : ∀ i : Fin m, a i ≤ b i := fun i ↦ by
    have hi := i.isLt
    exact hsup_le_inf ⟨i.1, by omega⟩ (by dsimp; omega)
  have hba : ∀ i : Fin m, (h : i.1 + 1 < m) → b i < a ⟨i.1 + 1, h⟩ := fun i hi ↦ by
    have hi_r : i.1 + 1 < r_cnt := by omega
    have hi2_r : (⟨i.1 + 1, hi_r⟩ : Fin r_cnt).1 + 1 < r_cnt := by dsimp; omega
    obtain ⟨z, hz⟩ := hκ_ne ⟨i.1 + 1, hi_r⟩
    have heq := open_ordConnected_eq_Ioo (isOpen_dichotomyRankSet hA _)
      (ordConnected_dichotomyRankSet hA _) (hκ_ne ⟨i.1 + 1, hi_r⟩)
      (hbdd_below_pos ⟨i.1 + 1, hi_r⟩ (by dsimp; omega))
      (hbdd_above ⟨i.1 + 1, hi_r⟩ hi2_r)
    have hz' : z ∈ Ioo (b i) (a ⟨i.1 + 1, hi⟩) := heq ▸ hz
    exact hz'.1.trans hz'.2
  have hgap_eq : ∀ j : Fin (m + 1),
      gapIntervalLeftBounded m hm a b j = dichotomyRankSet A (κ ⟨j.1, by omega⟩) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, gapIntervalLeftBounded_zero]
      have h0_eq : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin r_cnt) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [h0_eq]
      exact (open_ordConnected_eq_Iio (isOpen_dichotomyRankSet hA _)
        (ordConnected_dichotomyRankSet hA _) (hκ_ne ⟨0, by omega⟩) hnbb0
        (hbdd_above ⟨0, by omega⟩ (by dsimp; omega))).symm
    · by_cases hjm : j.1 < m
      · rw [gapIntervalLeftBounded_mid hm a b hj0 hjm]
        have hj_r : j.1 < r_cnt := by omega
        have hj_pos : 0 < (⟨j.1, hj_r⟩ : Fin r_cnt).1 := by dsimp; omega
        have hj_up : (⟨j.1, hj_r⟩ : Fin r_cnt).1 + 1 < r_cnt := by dsimp; omega
        have heq_b : b ⟨j.1 - 1, by omega⟩ = sInf (dichotomyRankSet A (κ ⟨j.1, hj_r⟩)) := by
          dsimp only [b]; congr 3; exact Fin.ext (by dsimp; omega)
        have heq_a : a ⟨j.1, hjm⟩ = sSup (dichotomyRankSet A (κ ⟨j.1, hj_r⟩)) := rfl
        rw [heq_b, heq_a]
        exact (open_ordConnected_eq_Ioo (isOpen_dichotomyRankSet hA _)
          (ordConnected_dichotomyRankSet hA _) (hκ_ne ⟨j.1, hj_r⟩)
          (hbdd_below_pos ⟨j.1, hj_r⟩ hj_pos) (hbdd_above ⟨j.1, hj_r⟩ hj_up)).symm
      · have hj_r : j.1 < r_cnt := by omega
        have hj_last : (⟨j.1, hj_r⟩ : Fin r_cnt) = ⟨r_cnt - 1, by omega⟩ := by
          have := j.isLt; exact Fin.ext (by dsimp; omega)
        rw [gapIntervalLeftBounded_ge hm a b hjm, hj_last]
        have heq_b : b ⟨m - 1, by omega⟩ =
            sInf (dichotomyRankSet A (κ ⟨r_cnt - 1, by omega⟩)) := by
          dsimp only [b]; congr 3; exact Fin.ext (by dsimp; omega)
        rw [heq_b]
        have hpos_last : 0 < (⟨r_cnt - 1, by omega⟩ : Fin r_cnt).1 := by dsimp; omega
        exact (open_ordConnected_eq_Ioi (isOpen_dichotomyRankSet hA _)
          (ordConnected_dichotomyRankSet hA _) (hκ_ne _)
          (hbdd_below_pos _ hpos_last) (hκ_last ▸ hub_last)).symm
  have hspec_eq : nonuniformSpectrum A = ⋃ i : Fin m, Icc (a i) (b i) := by
    rw [hspec_compl]
    have hu : (⋃ j : Fin r_cnt, dichotomyRankSet A (κ j)) =
        ⋃ j : Fin (m + 1), gapIntervalLeftBounded m hm a b j := by
      ext z; simp only [mem_iUnion]; constructor
      · rintro ⟨j, hj⟩
        exact ⟨⟨j.1, by omega⟩, (hgap_eq ⟨j.1, by omega⟩).symm ▸ hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨⟨j.1, by omega⟩, (hgap_eq j) ▸ hj⟩
    rw [hu]
    exact spectrum_eq_leftBounded_of_gaps m hm a b hab hba
  let r_emb : Fin (m + 1) → Fin (n + 1) := fun j ↦ κ ⟨j.1, by omega⟩
  have hr_last : r_emb (Fin.last m) = Fin.last n := by
    dsimp only [r_emb]
    have : (⟨(Fin.last m).1, by omega⟩ : Fin r_cnt) = ⟨r_cnt - 1, by omega⟩ := by
      refine Fin.ext ?_; simp only [Fin.val_last]; omega
    rw [this, hκ_last]
  refine ⟨m, hm, hm_le, a, b, r_emb, hspec_eq, hab, hba,
    fun i j hij ↦ κ.strictMono (by simp [Fin.lt_def, hij]), hr_last, hgap_eq,
    fun lam hlam ↦ h_id_last lam (hr_last ▸ (hgap_eq (Fin.last m) ▸ hlam)),
    fun i lam₁ hlam₁ lam₂ hlam₂ P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  have h1 : lam₁ ∈ dichotomyRankSet A (r_emb i.castSucc) := by
    rw [← hgap_eq i.castSucc]; exact hlam₁
  have h2 : lam₂ ∈ dichotomyRankSet A (r_emb i.succ) := by
    rw [← hgap_eq i.succ]; exact hlam₂
  obtain ⟨P₁', hP₁', hrk₁'⟩ := mem_dichotomyRankSet_iff.mp h1
  obtain ⟨P₂', hP₂', hrk₂'⟩ := mem_dichotomyRankSet_iff.mp h2
  rw [finrank_range_eq_of_hasNUEDOn_same hA (hasNUEDOn_iff.mpr (hasNUED_iff.mp hP₁)) hP₁', hrk₁',
    finrank_range_eq_of_hasNUEDOn_same hA (hasNUEDOn_iff.mpr (hasNUED_iff.mp hP₂)) hP₂', hrk₂']
  exact κ.strictMono (by simp [Fin.lt_def])

/-- **Proposition 3 (`\label{espectro}`, half nonuniform bounded growth)**:
if `x' = A(t) x` has half nonuniform bounded growth on `[0, +∞)`, then `nonuniformSpectrum A`
is bounded above and decomposes as `∅` (`m = 0`), a finite union `⋃ i : Fin m, Icc (a i) (b i)`
of `1 ≤ m ≤ n` disjoint nonempty compact intervals, or
`(-∞, b 0] ∪ ⋃ i, Icc (a (i + 1)) (b (i + 1))` (`1 ≤ m ≤ n` intervals), with `P = id` on the
rightmost gap and strictly increasing gap projector ranks
`finrank (range (P_i 0)) < finrank (range (P_{i+1} 0))`. -/
theorem prop3_spectral_decomposition_of_halfBoundedGrowth {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hbnd : HasHalfNonuniformBoundedGrowth A) :
    BddAbove (nonuniformSpectrum A) ∧
      (nonuniformSpectrum A = ∅ ∨
        (∃ (m : ℕ) (hm : 0 < m) (_ : m ≤ n) (a b : Fin m → ℝ)
          (r : Fin (m + 1) → Fin (n + 1)),
          nonuniformSpectrum A = (⋃ i : Fin m, Icc (a i) (b i)) ∧
          (∀ i : Fin m, a i ≤ b i) ∧
          (∀ i : Fin m, (h : i.1 + 1 < m) → b i < a ⟨i.1 + 1, h⟩) ∧
          StrictMono r ∧ r (Fin.last m) = Fin.last n ∧
          (∀ j : Fin (m + 1),
            gapIntervalLeftBounded m hm a b j = dichotomyRankSet A (r j)) ∧
          (∀ lam ∈ gapIntervalLeftBounded m hm a b (Fin.last m),
            HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
              (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))) ∧
          (∀ i : Fin m,
            ∀ lam₁ ∈ gapIntervalLeftBounded m hm a b i.castSucc,
            ∀ lam₂ ∈ gapIntervalLeftBounded m hm a b i.succ,
            ∀ P₁ P₂ : ℝ → Op n,
            HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) P₁ →
            HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) P₂ →
            Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
              Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap))) ∨
        (∃ (m : ℕ) (hm : 0 < m) (_ : m ≤ n) (a b : Fin m → ℝ)
          (r : Fin m → Fin (n + 1)),
          nonuniformSpectrum A =
            Iic (b ⟨0, hm⟩) ∪
              (⋃ i : Fin (m - 1), Icc (a ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 1, by omega⟩)) ∧
          (∀ i : Fin (m - 1), b ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩) ∧
          (∀ i : Fin (m - 1), a ⟨i.1 + 1, by omega⟩ ≤ b ⟨i.1 + 1, by omega⟩) ∧
          StrictMono r ∧ r ⟨m - 1, by omega⟩ = Fin.last n ∧
          (∀ j : Fin m,
            gapIntervalLeftUnbounded m hm a b j = dichotomyRankSet A (r j)) ∧
          (∀ lam ∈ gapIntervalLeftUnbounded m hm a b ⟨m - 1, by omega⟩,
            HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
              (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))) ∧
          (∀ i : Fin (m - 1),
            ∀ lam₁ ∈ gapIntervalLeftUnbounded m hm a b ⟨i.1, by omega⟩,
            ∀ lam₂ ∈ gapIntervalLeftUnbounded m hm a b ⟨i.1 + 1, by omega⟩,
            ∀ P₁ P₂ : ℝ → Op n,
            HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) P₁ →
            HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) P₂ →
            Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
              Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap)))) := by
  classical
  obtain ⟨_, ν, δ, _, _, _, hub_last, hspec_ub⟩ :=
    Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth hA hbnd
  refine ⟨⟨ν + δ, fun _ hx ↦ hspec_ub hx⟩, ?_⟩
  let S_act : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ (dichotomyRankSet A k).Nonempty
  have hlast_mem : Fin.last n ∈ S_act := by
    simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ν + δ + 1, hub_last (by rw [mem_Ioi]; linarith)⟩
  let r_cnt := S_act.card
  have hr_pos : 0 < r_cnt := Finset.card_pos.mpr ⟨Fin.last n, hlast_mem⟩
  have hr_le : r_cnt ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S_act
  let κ : Fin r_cnt ↪o Fin (n + 1) := S_act.orderEmbOfFin rfl
  have hκ_ne : ∀ i : Fin r_cnt, (dichotomyRankSet A (κ i)).Nonempty := fun i ↦ by
    have hm := S_act.orderEmbOfFin_mem rfl i
    simpa only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] using hm
  have hκ_last : κ ⟨r_cnt - 1, by omega⟩ = Fin.last n := by
    have hmem : Fin.last n ∈ Set.range κ := by
      rw [S_act.range_orderEmbOfFin rfl]; exact Finset.mem_coe.mpr hlast_mem
    obtain ⟨il, hil⟩ := hmem
    have hle : il ≤ ⟨r_cnt - 1, by omega⟩ := by
      simp only [Fin.le_iff_val_le_val]; omega
    exact le_antisymm (Fin.le_last _) (hil ▸ κ.monotone hle)
  have hU_union : (⋃ k : Fin (n + 1), dichotomyRankSet A k) =
      ⋃ i : Fin r_cnt, dichotomyRankSet A (κ i) := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      have hk_mem : k ∈ Set.range κ := by
        rw [S_act.range_orderEmbOfFin rfl, Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hk⟩⟩
      obtain ⟨i, rfl⟩ := hk_mem
      exact ⟨i, hk⟩
    · rintro ⟨i, hi⟩
      exact ⟨κ i, hi⟩
  have hspec_compl : nonuniformSpectrum A = (⋃ i : Fin r_cnt, dichotomyRankSet A (κ i))ᶜ := by
    rw [← hU_union, iUnion_dichotomyRankSet, compl_compl]
  have hbdd_above : ∀ i : Fin r_cnt, i.1 + 1 < r_cnt →
      BddAbove (dichotomyRankSet A (κ i)) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := hκ_ne ⟨i.1 + 1, hi⟩
    refine ⟨y, fun x hx ↦ (lt_of_mem_dichotomyRankSet hA (κ.strictMono ?_) hx hy).le⟩
    simp only [Fin.lt_def]; omega
  have hbdd_below_pos : ∀ i : Fin r_cnt, 0 < i.1 →
      BddBelow (dichotomyRankSet A (κ i)) := fun i hi ↦ by
    obtain ⟨x, hx⟩ := hκ_ne ⟨i.1 - 1, by omega⟩
    refine ⟨x, fun y hy ↦ (lt_of_mem_dichotomyRankSet hA (κ.strictMono ?_) hx hy).le⟩
    simp only [Fin.lt_def]; omega
  have hsup_le_inf : ∀ i : Fin r_cnt, (hi : i.1 + 1 < r_cnt) →
      sSup (dichotomyRankSet A (κ i)) ≤ sInf (dichotomyRankSet A (κ ⟨i.1 + 1, hi⟩)) := fun i hi ↦
    le_csInf (hκ_ne ⟨i.1 + 1, hi⟩) fun y hy ↦
      csSup_le (hκ_ne i) fun x hx ↦
        (lt_of_mem_dichotomyRankSet hA (κ.strictMono (by simp [Fin.lt_def])) hx hy).le
  have h_id_last : ∀ lam ∈ dichotomyRankSet A (Fin.last n),
      HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
        (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)) := fun lam hlam ↦ by
    obtain ⟨P, hP, hrk⟩ := mem_dichotomyRankSet_iff.mp hlam
    obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
    obtain ⟨hJ, _, hK, hα, hε0, hεα, _, hfwd, _⟩ := hasNUEDOnWith_iff.mp hP'
    have hB := locallyIntegrableOn_sub_smul_id hA lam
    have hPe : ∀ t : ℝ, 0 ≤ t → P t = ContinuousLinearMap.id ℝ (Euc n) := fun t ht ↦
      eq_id_of_finrank_range_eq_dim hB hP (hrk.trans (Fin.val_last n)) ht
    refine hasNUED_iff.mpr ⟨K, α, ε, hasNUEDOnWith_iff.mpr
      ⟨hJ, fun _ _ ↦ rfl, hK, hα, hε0, hεα,
        fun _ _ _ _ ↦ by simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
        fun t ht s hs hst ↦ hPe s hs ▸ hfwd t ht s hs hst, fun _ _ _ _ _ ↦ ?_⟩⟩
    rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (Real.exp_nonneg _)
  let i₀ : Fin r_cnt := ⟨0, hr_pos⟩
  by_cases hbb0 : BddBelow (dichotomyRankSet A (κ i₀))
  · exact Or.inr (Or.inr (prop3_leftUnbounded_case hA hr_pos hr_le (ν + δ) hub_last κ hκ_ne
      hκ_last hspec_compl hbdd_above hbdd_below_pos hsup_le_inf h_id_last hbb0))
  · by_cases hr1 : r_cnt = 1
    · left
      rw [hspec_compl, compl_empty_iff, eq_univ_iff_forall]
      intro z
      refine mem_iUnion.mpr ⟨i₀, ?_⟩
      have hi₀_last : κ i₀ = Fin.last n := by
        have : i₀ = ⟨r_cnt - 1, by omega⟩ := Fin.ext (by simp [i₀, hr1])
        rw [this, hκ_last]
      rw [open_ordConnected_eq_univ (ordConnected_dichotomyRankSet hA _) hbb0
        (hi₀_last ▸ hub_last)]
      exact mem_univ z
    · have hm : 0 < r_cnt - 1 := by omega
      exact Or.inr (Or.inl (prop3_leftBounded_case hA hm (by omega) hr_le (ν + δ) hub_last κ
        hκ_ne hκ_last hspec_compl hbdd_above hbdd_below_pos hsup_le_inf h_id_last hbb0))

/-- **Proposition 3 (`\label{espectro}`, two-sided nonuniform bounded growth)**:
if `0 < n` and `x' = A(t) x` has two-sided nonuniform bounded growth on `[0, +∞)`, then
`nonuniformSpectrum A` is nonempty, compact, and equal to `⋃ i : Fin m, Icc (a i) (b i)` for
some `1 ≤ m ≤ n` with `a 0 ≤ b 0 < a 1 ≤ ... ≤ b (m - 1)`, `P = 0` on `(-∞, a 0)`, `P = id` on
`(b (m - 1), +∞)`, and strictly increasing gap projector ranks across consecutive spectral gaps. -/
theorem prop3_spectral_decomposition_of_twoSidedBoundedGrowth {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume)
    (hbnd : HasTwoSidedNonuniformBoundedGrowth A) (hn : 0 < n) :
    (nonuniformSpectrum A).Nonempty ∧ IsCompact (nonuniformSpectrum A) ∧
      ∃ (m : ℕ) (hm : 0 < m) (_ : m ≤ n) (a b : Fin m → ℝ)
        (r : Fin (m + 1) → Fin (n + 1)),
        nonuniformSpectrum A = (⋃ i : Fin m, Icc (a i) (b i)) ∧
        (∀ i : Fin m, a i ≤ b i) ∧
        (∀ i : Fin m, (h : i.1 + 1 < m) → b i < a ⟨i.1 + 1, h⟩) ∧
        StrictMono r ∧ r 0 = 0 ∧ r (Fin.last m) = Fin.last n ∧
        (∀ j : Fin (m + 1),
          gapIntervalLeftBounded m hm a b j = dichotomyRankSet A (r j)) ∧
        (∀ lam ∈ gapIntervalLeftBounded m hm a b 0,
          HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
            (fun _ ↦ (0 : Op n))) ∧
        (∀ lam ∈ gapIntervalLeftBounded m hm a b (Fin.last m),
          HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
            (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))) ∧
        (∀ i : Fin m,
          ∀ lam₁ ∈ gapIntervalLeftBounded m hm a b i.castSucc,
          ∀ lam₂ ∈ gapIntervalLeftBounded m hm a b i.succ,
          ∀ P₁ P₂ : ℝ → Op n,
          HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) P₁ →
          HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) P₂ →
          Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
            Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap)) := by
  obtain ⟨M, ν, δ, _, _, _, hsub0, hspec_cc⟩ :=
    Iio_subset_dichotomyRankSet_zero_of_twoSidedBoundedGrowth hA hbnd
  have hcomp : IsCompact (nonuniformSpectrum A) :=
    isCompact_Icc.of_isClosed_subset (isClosed_nonuniformSpectrum hA) hspec_cc
  have h0_ne : (dichotomyRankSet A 0).Nonempty := ⟨-(ν + δ) - 1, hsub0 (by rw [mem_Iio]; linarith)⟩
  obtain ⟨_, hdecomp⟩ := prop3_spectral_decomposition_of_halfBoundedGrowth hA
    hbnd.hasHalfNonuniformBoundedGrowth
  rcases hdecomp with hemp | ⟨m, hm, hm_le, a, b, r, hspec_eq, hab, hba, hr_mono, hr_last,
      hgap_eq, h_id, h_rk⟩ | ⟨m, hm, hm_le, a, b, r, hspec_eq, _, _, _, _, _, _, _⟩
  · exfalso
    obtain ⟨_, ν', δ', _, _, _, hub_last, _⟩ :=
      Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth hA hbnd.hasHalfNonuniformBoundedGrowth
    have hlast_ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    obtain ⟨x₀, hx₀⟩ := h0_ne
    have hcompl_univ : (univ : Set ℝ) ⊆ (nonuniformSpectrum A)ᶜ := by rw [hemp, compl_empty]
    have huniv_sub := subset_dichotomyRankSet_of_isPreconnected hA isPreconnected_univ
      hcompl_univ (mem_univ x₀) hx₀
    have hx_last : ν' + δ' + 1 ∈ dichotomyRankSet A (Fin.last n) :=
      hub_last (by rw [mem_Ioi]; linarith)
    exact Set.disjoint_left.mp (disjoint_dichotomyRankSet hA hlast_ne)
      (huniv_sub (mem_univ (ν' + δ' + 1))) hx_last
  · have hr0 : r 0 = 0 := by
      by_contra hne
      let z₀ := min (-(ν + δ) - 1) (a ⟨0, hm⟩ - 1)
      have hz0 : z₀ ∈ dichotomyRankSet A 0 :=
        hsub0 (by rw [mem_Iio]; exact (min_le_left _ _).trans_lt (by linarith))
      have hzr : z₀ ∈ dichotomyRankSet A (r 0) := by
        rw [← hgap_eq 0, gapIntervalLeftBounded_zero, mem_Iio]
        exact (min_le_right _ _).trans_lt (by linarith)
      exact Set.disjoint_left.mp (disjoint_dichotomyRankSet hA (Ne.symm hne)) hz0 hzr
    refine ⟨⟨a ⟨0, hm⟩, hspec_eq ▸ mem_iUnion.mpr ⟨⟨0, hm⟩, left_mem_Icc.mpr (hab _)⟩⟩, hcomp,
      m, hm, hm_le, a, b, r, hspec_eq, hab, hba, hr_mono, hr0, hr_last, hgap_eq, ?_, h_id, h_rk⟩
    intro lam hlam
    have hlam_r0 : lam ∈ dichotomyRankSet A 0 := hr0 ▸ (hgap_eq 0 ▸ hlam)
    obtain ⟨P, hP, hrk⟩ := mem_dichotomyRankSet_iff.mp hlam_r0
    obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
    obtain ⟨hJ, _, hK, hα, hε0, hεα, _, _, hbwd⟩ := hasNUEDOnWith_iff.mp hP'
    have hB := locallyIntegrableOn_sub_smul_id hA lam
    have hPe : ∀ t : ℝ, 0 ≤ t → P t = 0 := fun t ht ↦
      eq_zero_of_finrank_range_eq_zero hB hP hrk ht
    refine hasNUED_iff.mpr ⟨K, α, ε, hasNUEDOnWith_iff.mpr
      ⟨hJ, fun _ _ ↦ by simp only [IsIdempotentElem, mul_zero], hK, hα, hε0, hεα,
        fun _ _ _ _ ↦ by simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero],
        fun _ _ _ _ _ ↦ ?_, fun t ht s hs hts ↦ hPe s hs ▸ hbwd t ht s hs hts⟩⟩
    rw [ContinuousLinearMap.comp_zero, norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (Real.exp_nonneg _)
  · exfalso
    let z₀ := min (-(ν + δ) - 1) (b ⟨0, hm⟩ - 1)
    have hz0 : z₀ ∈ dichotomyRankSet A 0 :=
      hsub0 (by rw [mem_Iio]; exact (min_le_left _ _).trans_lt (by linarith))
    have hz_spec : z₀ ∈ nonuniformSpectrum A :=
      hspec_eq ▸ Or.inl ((min_le_right _ _).trans (by linarith))
    have hz_compl : z₀ ∈ (nonuniformSpectrum A)ᶜ := by
      rw [← iUnion_dichotomyRankSet]; exact mem_iUnion.mpr ⟨0, hz0⟩
    exact hz_compl hz_spec

/-- Unconditional non-degenerate `n = 2` (`0 < 2`) joint-hypothesis witness for
`prop3_spectral_decomposition_of_twoSidedBoundedGrowth`: the hyperbolic diagonal system
`A(t) = diag(-1, 1)` on `ℝ²` is locally integrable on `[0, +∞)`, satisfies
`HasTwoSidedNonuniformBoundedGrowth A`, and yields the spectral interval decomposition. -/
theorem prop3_spectral_decomposition_of_twoSidedBoundedGrowth_witness :
    let A : ℝ → Op 2 := fun _ ↦ matrixToEuclideanCLM (Matrix.diagonal ![-1, 1])
    LocallyIntegrableOn A (Ici 0) volume ∧ HasTwoSidedNonuniformBoundedGrowth A ∧
      (nonuniformSpectrum A).Nonempty ∧ IsCompact (nonuniformSpectrum A) ∧
      ∃ (m : ℕ) (hm : 0 < m) (_ : m ≤ 2) (a b : Fin m → ℝ)
        (r : Fin (m + 1) → Fin (2 + 1)),
        nonuniformSpectrum A = (⋃ i : Fin m, Icc (a i) (b i)) ∧
        (∀ i : Fin m, a i ≤ b i) ∧
        (∀ i : Fin m, (h : i.1 + 1 < m) → b i < a ⟨i.1 + 1, h⟩) ∧
        StrictMono r ∧ r 0 = 0 ∧ r (Fin.last m) = Fin.last 2 ∧
        (∀ j : Fin (m + 1),
          gapIntervalLeftBounded m hm a b j = dichotomyRankSet A (r j)) ∧
        (∀ lam ∈ gapIntervalLeftBounded m hm a b 0,
          HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc 2))
            (fun _ ↦ (0 : Op 2))) ∧
        (∀ lam ∈ gapIntervalLeftBounded m hm a b (Fin.last m),
          HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc 2))
            (fun _ ↦ ContinuousLinearMap.id ℝ (Euc 2))) ∧
        (∀ i : Fin m,
          ∀ lam₁ ∈ gapIntervalLeftBounded m hm a b i.castSucc,
          ∀ lam₂ ∈ gapIntervalLeftBounded m hm a b i.succ,
          ∀ P₁ P₂ : ℝ → Op 2,
          HasNUED (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc 2)) P₁ →
          HasNUED (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc 2)) P₂ →
          Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) <
            Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap)) := by
  let A : ℝ → Op 2 := fun _ ↦ matrixToEuclideanCLM (Matrix.diagonal ![-1, 1])
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume := locallyIntegrableOn_const _
  have hA_apply : ∀ t (v : Euc 2), A t v = WithLp.toLp 2 ![-v 0, v 1] := fun _ v ↦ by
    ext i
    fin_cases i <;>
      simp [A, matrixToEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hD_apply : ∀ (t s : ℝ) (v : Euc 2),
      matrixToEuclideanCLM (Matrix.diagonal ![Real.exp (-(t - s)), Real.exp (t - s)]) v =
        WithLp.toLp 2 ![Real.exp (-(t - s)) * v 0, Real.exp (t - s) * v 1] := fun t s v ↦ by
    ext i
    fin_cases i <;>
      simp [matrixToEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hlin_A : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
      linEvol A t s =
        matrixToEuclideanCLM (Matrix.diagonal ![Real.exp (-(t - s)), Real.exp (t - s)]) := by
    intro t s ht hs
    ext1 v
    rw [hD_apply t s v]
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    let e1 : Euc 2 := EuclideanSpace.single 1 1
    let x : ℝ → Euc 2 := fun r ↦
      (Real.exp (-(r - s)) * v 0) • e0 + (Real.exp (r - s) * v 1) • e1
    have hx_apply : ∀ r : ℝ,
        x r = WithLp.toLp 2 ![Real.exp (-(r - s)) * v 0, Real.exp (r - s) * v 1] := fun r ↦ by
      ext i
      fin_cases i <;> simp [x, e0, e1, EuclideanSpace.single]
    have hx_s : x s = v := by
      ext i
      fin_cases i <;> simp [x, e0, e1, EuclideanSpace.single]
    have hx_deriv : ∀ u : ℝ, HasDerivAt x (A u (x u)) u := fun u ↦ by
      have h0 : HasDerivAt (fun r : ℝ ↦ -(r - s)) (-1) u :=
        (((hasDerivAt_id' u).sub_const s).neg).congr_deriv (by norm_num)
      have hd0 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r - s)) * v 0)
          ((-Real.exp (-(u - s))) * v 0) u :=
        (h0.exp.mul_const (v 0)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun r : ℝ ↦ r - s) 1 u := (hasDerivAt_id' u).sub_const s
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r - s) * v 1)
          (Real.exp (u - s) * v 1) u :=
        (h1.exp.mul_const (v 1)).congr_deriv (by ring)
      refine ((hd0.smul_const e0).add (hd1.smul_const e1)).congr_deriv ?_
      ext i
      fin_cases i <;> simp [e0, e1, hA_apply, hx_apply, EuclideanSpace.single]
    rw [← hx_apply t]
    exact (eq_linEvol_of_hasDerivAt hA_loc hs hx_s hx_deriv ht).symm
  have hnorm_le : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      ‖linEvol A t s‖ ≤ 1 * Real.exp (1 * |t - s| + 0 * s) := fun t s ht hs ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hlin_A ht hs, hD_apply t s v]
    have hsq : ‖WithLp.toLp 2 ![Real.exp (-(t - s)) * v 0, Real.exp (t - s) * v 1]‖ ^ 2 ≤
        (Real.exp |t - s| * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have ha : Real.exp (-(t - s)) ^ 2 ≤ Real.exp |t - s| ^ 2 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (neg_le_abs _)) 2
      have hb : Real.exp (t - s) ^ 2 ≤ Real.exp |t - s| ^ 2 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (le_abs_self _)) 2
      have h1 : (Real.exp (-(t - s)) * v 0) ^ 2 = Real.exp (-(t - s)) ^ 2 * v 0 ^ 2 := by ring
      have h2 : (Real.exp (t - s) * v 1) ^ 2 = Real.exp (t - s) ^ 2 * v 1 ^ 2 := by ring
      rw [h1, h2]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hnorm := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    simpa only [one_mul, zero_mul, add_zero] using hnorm
  have hbnd : HasTwoSidedNonuniformBoundedGrowth A :=
    hasTwoSidedNonuniformBoundedGrowth_iff.mpr ⟨1, 1, 0, le_rfl, zero_le_one, le_rfl, hnorm_le⟩
  exact ⟨hA_loc, hbnd,
    prop3_spectral_decomposition_of_twoSidedBoundedGrowth hA_loc hbnd (by decide)⟩

end PropositionThree

end Papers.arxiv_2108_06416
