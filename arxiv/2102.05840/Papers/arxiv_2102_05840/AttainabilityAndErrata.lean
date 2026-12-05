module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2102_05840.Defs

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Non-Attainability of Total Variation Distance and Source Counterexamples

This module formalizes in Lean under standard Lean axioms:

1. **Section 6, Example 6.1 (`\label{exm4}`)**: Two Borel probability measures `example61Mu` and
   `example61Nu` on `(0, 1)` whose total variation distance is `4 / 3`
   (`2 * sup_B |μ(B) - ν(B)| = 4 / 3`, i.e., `sup_B |μ(B) - ν(B)| = 2 / 3`), yet this distance is
   never attained by any open set, any closed set, or any continuous bounded function
   (`example61_not_attained_isOpen`, `example61_not_attained_isClosed`,
   `example61_not_attained_continuous`).
2. **Counterexamples to unguarded statements in `arXiv:2102.05840v2`** (see
   `Papers/arxiv-2102.05840/README.md`, `## Formalization Notes`):
   - `erratum_prop32_unbounded_vague_counterexample`: on discrete `ℕ` (a σ-compact LCH space),
     `ν_n = n δ_n` converges vaguely to `0` (`∀ f ∈ C_c(ℕ)`), yet `∫ (m + 1)⁻¹ dν_n → 1 ≠ 0`
     for `(m + 1)⁻¹ ∈ C_0(ℕ)` (Proposition 3.2 `\label{pro2}` requires uniform boundedness).
   - `erratum_lem36_non_proper_hilbert_counterexample` and
     `erratum_rem25_non_proper_vague_counterexample`: on `ℓ²(ℕ)`, `ν_n = δ_{e_n}` converges vaguely
     to `0`, yet `A = {e_n : n ∈ ℕ}` has `ν_n(A) = 1`, refuting Lemma 3.6 (`\label{lem5}`) and
     Remark 2.5 (`main.tex:226-228`) for Theorem 2.3 `(III)` and `(IV)`.
   - `erratum_thm28_cofinite_nat_counterexample` and
     `erratum_thm28_cofinite_nat_proper_closed_finite`: on `CofiniteTopology ℕ`, singletons `{k}`
     form infinitely many pairwise disjoint nonempty closed sets and every proper closed set is
     finite, yet convergence on all closed sets implies setwise convergence.
   - `erratum_zariski_countable_algClosed_counterexample`: over the countable algebraically closed
     field `K = AlgebraicClosure (ZMod 2)`, every singleton in `𝔸²_K` is Zariski closed, so
     convergence of probability measures on all Zariski closed sets implies TV convergence
     (Corollary 4.7 `\label{cor1}` requires an uncountable base field, while Proposition 4.8
     `\label{pro1}` and Proposition 5.8 are disproved over all algebraically closed fields in
     `ZariskiMeasures.lean`).
   - `erratum_thm210_unbounded_uniformlyContinuous_counterexample`: for `δ_1` and `δ_0` on `ℝ`,
     integrals of uniformly continuous functions `x ↦ C · max 0 (min 1 x)` differ by `|C|`, so
     the supremum without `∩ M_γ(X)` is unbounded (Theorem 2.12 `(VII)` and Corollary 5.7).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_05840

/-! ### 1. Section 6, Example 6.1 (`\label{exm4}`): Non-attainability of TV distance on `(0, 1)` -/

section Example61

/-- The open unit interval `(0, 1) ⊂ ℝ` equipped with its subspace topology and Borel σ-algebra. -/
abbrev UnitOpen := Ioo (0 : ℝ) 1

private lemma unitOpen_meas_emb : MeasurableEmbedding (Subtype.val : UnitOpen → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioo

/-- Ambient measure on `ℝ` defining `μ = ½ L¹|_{(0,1)} + ½ δ_{2/3}`. -/
def example61MuRaw : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Ioo (0 : ℝ) 1) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (2 / 3 : ℝ)

/-- Ambient measure on `ℝ` defining `ν = L¹|_{(0,1/3)} + L¹|_{(2/3,1)} + ⅓ δ_{1/3}`. -/
def example61NuRaw : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) (1 / 3)) + volume.restrict (Ioo (2 / 3 : ℝ) 1) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (1 / 3 : ℝ)

/-- The Borel probability measure `μ = ½ L¹|_{(0,1)} + ½ δ_{2/3}` on `(0, 1)`. -/
def example61Mu : Measure UnitOpen :=
  Measure.comap Subtype.val example61MuRaw

/-- The Borel probability measure `ν = L¹|_{(0,1/3)} + L¹|_{(2/3,1)} + ⅓ δ_{1/3}` on `(0, 1)`. -/
def example61Nu : Measure UnitOpen :=
  Measure.comap Subtype.val example61NuRaw

/-- The positive Hahn set `P = (1/3, 2/3]` for `μ - ν` inside `(0, 1)`. -/
def example61PosSet : Set UnitOpen :=
  {x : UnitOpen | 1 / 3 < (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3}

/-- The point `1 / 3 ∈ (0, 1)`. -/
def unitOpenOneThird : UnitOpen := ⟨1 / 3, by norm_num⟩

/-- The point `2 / 3 ∈ (0, 1)`. -/
def unitOpenTwoThirds : UnitOpen := ⟨2 / 3, by norm_num⟩

lemma measurableSet_example61PosSet : MeasurableSet example61PosSet :=
  (measurableSet_Ioc (a := (1 / 3 : ℝ)) (b := 2 / 3)).preimage measurable_subtype_coe

private lemma example61Mu_apply {S : Set UnitOpen} (hS : MeasurableSet S) :
    example61Mu S = example61MuRaw (Subtype.val '' S) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ unitOpen_meas_emb.measurableSet_image.mpr ht) _ hS

private lemma example61Nu_apply {S : Set UnitOpen} (hS : MeasurableSet S) :
    example61Nu S = example61NuRaw (Subtype.val '' S) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ unitOpen_meas_emb.measurableSet_image.mpr ht) _ hS

private lemma example61MuRaw_apply (T : Set ℝ) :
    example61MuRaw T =
      ENNReal.ofReal (1 / 2) * volume (T ∩ Ioo (0 : ℝ) 1) +
        ENNReal.ofReal (1 / 2) * Measure.dirac (2 / 3 : ℝ) T := by
  rw [example61MuRaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo]

private lemma example61NuRaw_apply (T : Set ℝ) :
    example61NuRaw T =
      volume (T ∩ Ioo (0 : ℝ) (1 / 3)) + volume (T ∩ Ioo (2 / 3 : ℝ) 1) +
        ENNReal.ofReal (1 / 3) * Measure.dirac (1 / 3 : ℝ) T := by
  rw [example61NuRaw, add_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo]

lemma example61Mu_univ : example61Mu univ = 1 := by
  rw [example61Mu_apply MeasurableSet.univ, Subtype.coe_image_univ, example61MuRaw_apply,
    inter_self, Real.volume_Ioo, sub_zero, Measure.dirac_apply_of_mem (by norm_num), mul_one,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma example61Nu_univ : example61Nu univ = 1 := by
  rw [example61Nu_apply MeasurableSet.univ, Subtype.coe_image_univ, example61NuRaw_apply,
    inter_eq_right.mpr (Ioo_subset_Ioo_right (by norm_num)),
    inter_eq_right.mpr (Ioo_subset_Ioo_left (by norm_num)),
    Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    Measure.dirac_apply_of_mem (by norm_num), mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance instIsProbabilityMeasureExample61Mu : IsProbabilityMeasure example61Mu where
  measure_univ := example61Mu_univ

instance instIsProbabilityMeasureExample61Nu : IsProbabilityMeasure example61Nu where
  measure_univ := example61Nu_univ

lemma example61Mu_posSet : example61Mu example61PosSet = ENNReal.ofReal (2 / 3) := by
  rw [example61Mu_apply measurableSet_example61PosSet, example61MuRaw_apply]
  have himg : Subtype.val '' example61PosSet = Ioc (1 / 3 : ℝ) (2 / 3) := by
    ext y; simp only [mem_image, example61PosSet, mem_ofPred_eq, mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
  rw [himg, inter_eq_left.mpr (Ioc_subset_Ioo (by norm_num) (by norm_num)),
    Real.volume_Ioc, Measure.dirac_apply_of_mem (by norm_num), mul_one,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma example61Nu_posSet : example61Nu example61PosSet = 0 := by
  rw [example61Nu_apply measurableSet_example61PosSet, example61NuRaw_apply]
  have himg : Subtype.val '' example61PosSet = Ioc (1 / 3 : ℝ) (2 / 3) := by
    ext y; simp only [mem_image, example61PosSet, mem_ofPred_eq, mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
  have h1 : Ioc (1 / 3 : ℝ) (2 / 3) ∩ Ioo (0 : ℝ) (1 / 3) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro h _; linarith [h.1]
  have h2 : Ioc (1 / 3 : ℝ) (2 / 3) ∩ Ioo (2 / 3 : ℝ) 1 = ∅ := by
    ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro h _; linarith [h.2]
  have hnot13 : (1 / 3 : ℝ) ∉ Ioc (1 / 3 : ℝ) (2 / 3) := by simp
  rw [himg, h1, h2, measure_empty, add_zero,
    Measure.dirac_apply' (1 / 3) measurableSet_Ioc, indicator_of_notMem hnot13, mul_zero,
    add_zero]

/-- `example61PosSetᶜ = (0, 1/3] ∪ (2/3, 1)` is a Hahn decomposition for
`(example61Mu, example61Nu)` (`μ ≤ ν` on `example61PosSetᶜ` and `ν ≤ μ` on `example61PosSet`). -/
theorem example61_isHahnDecomposition :
    IsHahnDecomposition example61Mu example61Nu example61PosSetᶜ where
  measurableSet := measurableSet_example61PosSet.compl
  le_on := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    set T := S ∩ example61PosSetᶜ
    have hT_meas : MeasurableSet T := hS.inter measurableSet_example61PosSet.compl
    have hsub : T ⊆ example61PosSetᶜ := inter_subset_right
    rw [example61Mu_apply hT_meas, example61Nu_apply hT_meas,
      example61MuRaw_apply, example61NuRaw_apply]
    have himg_sub : Subtype.val '' T ⊆ Ioo (0 : ℝ) (1 / 3) ∪ {1 / 3} ∪ Ioo (2 / 3 : ℝ) 1 := by
      rintro y ⟨x, hx, rfl⟩
      have hnot : ¬ (1 / 3 < (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3) := hsub hx
      have hx0 : 0 < (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) < 1 := x.2.2
      by_cases h1 : (x : ℝ) < 1 / 3
      · exact Or.inl (Or.inl ⟨hx0, h1⟩)
      · push Not at h1
        by_cases h2 : (x : ℝ) = 1 / 3
        · exact Or.inl (Or.inr h2)
        · have h3 : 1 / 3 < (x : ℝ) := lt_of_le_of_ne h1 (Ne.symm h2)
          have h4 : 2 / 3 < (x : ℝ) := lt_of_not_ge fun hle ↦ hnot ⟨h3, hle⟩
          exact Or.inr ⟨h4, hx1⟩
    have hvol_le :
        volume (Subtype.val '' T ∩ Ioo (0 : ℝ) 1) ≤
          volume (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) +
            volume (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) := by
      have hunion_sub :
          Subtype.val '' T ∩ Ioo (0 : ℝ) 1 ⊆
            (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) ∪
              (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) ∪ {1 / 3} := by
        intro y hy
        rcases himg_sub hy.1 with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hy.1, h1⟩)
        · exact Or.inr h2
        · exact Or.inl (Or.inr ⟨hy.1, h3⟩)
      calc volume (Subtype.val '' T ∩ Ioo (0 : ℝ) 1)
          ≤ volume ((Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) ∪
              (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) ∪ {1 / 3}) := measure_mono hunion_sub
        _ ≤ volume ((Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) ∪
              (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1)) + volume ({1 / 3} : Set ℝ) :=
            measure_union_le _ _
        _ ≤ volume (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) +
              volume (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) := by
            rw [Real.volume_singleton, add_zero]
            exact measure_union_le _ _
    have hdirac_zero : Measure.dirac (2 / 3 : ℝ) (Subtype.val '' T) = 0 := by
      rw [Measure.dirac_apply' _ (unitOpen_meas_emb.measurableSet_image.mpr hT_meas),
        indicator_of_notMem]
      rintro ⟨x, hx, hxval⟩
      exact hsub hx ⟨by linarith, by linarith⟩
    rw [hdirac_zero, mul_zero, add_zero]
    calc ENNReal.ofReal (1 / 2) * volume (Subtype.val '' T ∩ Ioo (0 : ℝ) 1)
        ≤ 1 * (volume (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) +
            volume (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1)) := by
          refine mul_le_mul' ?_ hvol_le
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = volume (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) +
            volume (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) := one_mul _
      _ ≤ volume (Subtype.val '' T ∩ Ioo (0 : ℝ) (1 / 3)) +
            volume (Subtype.val '' T ∩ Ioo (2 / 3 : ℝ) 1) +
            ENNReal.ofReal (1 / 3) * Measure.dirac (1 / 3 : ℝ) (Subtype.val '' T) :=
          le_self_add
  ge_on_compl := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS, compl_compl]
    have hnu : example61Nu (S ∩ example61PosSet) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq example61Nu_posSet) bot_le
    rw [hnu]; exact bot_le

/-- The total variation distance between `example61Mu` and `example61Nu` is
`MeasureTheory.tvDist μ ν = 4 / 3` (so `sup_B |μ(B) - ν(B)| = 2 / 3` and
`2 * sup_B |μ(B) - ν(B)| = 4 / 3`). -/
theorem example61_tvDist :
    MeasureTheory.tvDist example61Mu example61Nu = 4 / 3 := by
  have hP := measurableSet_example61PosSet
  have hmu_P : example61Mu.real example61PosSet = 2 / 3 := by
    rw [measureReal_def, example61Mu_posSet, ENNReal.toReal_ofReal (by norm_num)]
  have hnu_P : example61Nu.real example61PosSet = 0 := by
    rw [measureReal_def, example61Nu_posSet, ENNReal.toReal_zero]
  have hmu_Pc : example61Mu.real example61PosSetᶜ = 1 / 3 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Mu) hP
    rw [probReal_univ] at h1
    linarith
  have hnu_Pc : example61Nu.real example61PosSetᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Nu) hP
    rw [probReal_univ] at h1
    linarith
  rw [example61_isHahnDecomposition.tvDist_eq, compl_compl, hmu_Pc, hnu_Pc, hmu_P, hnu_P]
  norm_num

private lemma example61Mu_singleton_twoThirds :
    example61Mu {unitOpenTwoThirds} = ENNReal.ofReal (1 / 2) := by
  rw [example61Mu_apply (measurableSet_singleton _), image_singleton, example61MuRaw_apply]
  have hvol : volume ({(unitOpenTwoThirds : ℝ)} ∩ Ioo (0 : ℝ) 1) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_singleton) bot_le
  rw [hvol, mul_zero, zero_add, Measure.dirac_apply_of_mem (by simp [unitOpenTwoThirds]), mul_one]

private lemma example61Nu_singleton_oneThird :
    example61Nu {unitOpenOneThird} = ENNReal.ofReal (1 / 3) := by
  rw [example61Nu_apply (measurableSet_singleton _), image_singleton, example61NuRaw_apply]
  have h1 : volume ({(unitOpenOneThird : ℝ)} ∩ Ioo (0 : ℝ) (1 / 3)) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_singleton) bot_le
  have h2 : volume ({(unitOpenOneThird : ℝ)} ∩ Ioo (2 / 3 : ℝ) 1) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_singleton) bot_le
  rw [h1, h2, add_zero, zero_add, Measure.dirac_apply_of_mem (by simp [unitOpenOneThird]), mul_one]

private lemma example61_open_interval_right {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (2 / 3 : ℝ) (2 / 3 + δ)
    J ⊆ example61PosSetᶜ ∧
    example61Mu.real J = δ / 2 ∧
    example61Nu.real J = δ := by
  intro J
  have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage measurable_subtype_coe
  have hJ_sub : J ⊆ example61PosSetᶜ := by
    intro x hx; rw [mem_compl_iff, example61PosSet, mem_ofPred_eq]
    have hx' : (x : ℝ) ∈ Ioo (2 / 3 : ℝ) (2 / 3 + δ) := hx
    rintro ⟨_, h2⟩; linarith [hx'.1]
  have himg : Subtype.val '' J = Ioo (2 / 3 : ℝ) (2 / 3 + δ) := by
    ext y; simp only [J, mem_image, mem_preimage, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
  have hmu : example61Mu.real J = δ / 2 := by
    rw [measureReal_def, example61Mu_apply hJ_meas, himg, example61MuRaw_apply,
      inter_eq_left.mpr (Ioo_subset_Ioo (by norm_num) (by linarith)),
      Real.volume_Ioo, Measure.dirac_apply' (2 / 3) measurableSet_Ioo,
      indicator_of_notMem (by simp),
      mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hnu : example61Nu.real J = δ := by
    have hdisj : Ioo (2 / 3 : ℝ) (2 / 3 + δ) ∩ Ioo (0 : ℝ) (1 / 3) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h _; linarith [h.1]
    rw [measureReal_def, example61Nu_apply hJ_meas, himg, example61NuRaw_apply,
      hdisj, measure_empty, zero_add,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (by linarith)),
      Real.volume_Ioo, Measure.dirac_apply' (1 / 3) measurableSet_Ioo,
      indicator_of_notMem (by rw [mem_Ioo]; norm_num),
      mul_zero, add_zero, ENNReal.toReal_ofReal (by linarith)]
    ring
  exact ⟨hJ_sub, hmu, hnu⟩

private lemma example61_open_interval_left {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (1 / 3 : ℝ) (1 / 3 + δ)
    J ⊆ example61PosSet ∧
    example61Mu.real J = δ / 2 ∧
    example61Nu.real J = 0 := by
  intro J
  have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage measurable_subtype_coe
  have hJ_sub : J ⊆ example61PosSet := by
    intro x hx; rw [example61PosSet, mem_ofPred_eq]
    have hx' : (x : ℝ) ∈ Ioo (1 / 3 : ℝ) (1 / 3 + δ) := hx
    exact ⟨hx'.1, by linarith [hx'.2]⟩
  have himg : Subtype.val '' J = Ioo (1 / 3 : ℝ) (1 / 3 + δ) := by
    ext y; simp only [J, mem_image, mem_preimage, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
  have hmu : example61Mu.real J = δ / 2 := by
    rw [measureReal_def, example61Mu_apply hJ_meas, himg, example61MuRaw_apply,
      inter_eq_left.mpr (Ioo_subset_Ioo (by norm_num) (by linarith)),
      Real.volume_Ioo, Measure.dirac_apply' (2 / 3) measurableSet_Ioo,
      indicator_of_notMem fun h ↦ by linarith [h.2, hδ1],
      mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hnu : example61Nu.real J = 0 := by
    have hnu0 : example61Nu J = 0 :=
      le_antisymm ((measure_mono hJ_sub).trans_eq example61Nu_posSet) bot_le
    rw [measureReal_def, hnu0, ENNReal.toReal_zero]
  exact ⟨hJ_sub, hmu, hnu⟩

/-- No open subset `B ⊂ (0, 1)` attains the
total variation distance (`2 * |μ(B) - ν(B)| < 4 / 3`, equivalently `|μ(B) - ν(B)| < 2 / 3`). -/
theorem example61_not_attained_isOpen {B : Set UnitOpen} (hB : IsOpen B) :
    |example61Mu.real B - example61Nu.real B| < 2 / 3 := by
  have hP := measurableSet_example61PosSet
  have hBm : MeasurableSet B := hB.measurableSet
  have hdisj_BP : Disjoint (B ∩ example61PosSet) (B ∩ example61PosSetᶜ) :=
    Disjoint.mono_left inter_subset_right
      (Disjoint.mono_right inter_subset_right disjoint_compl_right)
  have hmu_split : example61Mu.real B =
      example61Mu.real (B ∩ example61PosSet) + example61Mu.real (B ∩ example61PosSetᶜ) := by
    rw [← measureReal_union hdisj_BP (hBm.inter hP.compl), inter_union_compl]
  have hnu_split : example61Nu.real B =
      example61Nu.real (B ∩ example61PosSet) + example61Nu.real (B ∩ example61PosSetᶜ) := by
    rw [← measureReal_union hdisj_BP (hBm.inter hP.compl), inter_union_compl]
  have hnu_BP : example61Nu.real (B ∩ example61PosSet) = 0 := by
    have h0 : example61Nu (B ∩ example61PosSet) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq example61Nu_posSet) bot_le
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hmu_BP_le : example61Mu.real (B ∩ example61PosSet) ≤ 2 / 3 := by
    calc example61Mu.real (B ∩ example61PosSet)
        ≤ example61Mu.real example61PosSet := measureReal_mono inter_subset_right
      _ = 2 / 3 := by rw [measureReal_def, example61Mu_posSet, ENNReal.toReal_ofReal (by norm_num)]
  have hcompl_le : example61Mu.real (B ∩ example61PosSetᶜ) ≤
      example61Nu.real (B ∩ example61PosSetᶜ) := by
    have h1 : (example61Mu.restrict example61PosSetᶜ) (B ∩ example61PosSetᶜ) ≤
        (example61Nu.restrict example61PosSetᶜ) (B ∩ example61PosSetᶜ) :=
      example61_isHahnDecomposition.le_on (B ∩ example61PosSetᶜ)
    rw [Measure.restrict_apply (hBm.inter hP.compl), inter_eq_left.mpr inter_subset_right,
      Measure.restrict_apply (hBm.inter hP.compl), inter_eq_left.mpr inter_subset_right] at h1
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  have hnu_Pc : example61Nu.real example61PosSetᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Nu) hP
    rw [probReal_univ] at h1
    have h2 : example61Nu.real example61PosSet = 0 := by
      rw [measureReal_def, example61Nu_posSet, ENNReal.toReal_zero]
    linarith
  have hmu_Pc : example61Mu.real example61PosSetᶜ = 1 / 3 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Mu) hP
    rw [probReal_univ] at h1
    have h2 : example61Mu.real example61PosSet = 2 / 3 := by
      rw [measureReal_def, example61Mu_posSet, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hdiff_le : example61Nu.real (B ∩ example61PosSetᶜ) -
      example61Mu.real (B ∩ example61PosSetᶜ) ≤ 2 / 3 := by
    have h_le_diff : example61Mu.real (example61PosSetᶜ \ (B ∩ example61PosSetᶜ)) ≤
        example61Nu.real (example61PosSetᶜ \ (B ∩ example61PosSetᶜ)) := by
      have h1 : (example61Mu.restrict example61PosSetᶜ)
          (example61PosSetᶜ \ (B ∩ example61PosSetᶜ)) ≤
          (example61Nu.restrict example61PosSetᶜ)
            (example61PosSetᶜ \ (B ∩ example61PosSetᶜ)) :=
        example61_isHahnDecomposition.le_on _
      rw [Measure.restrict_apply (hP.compl.diff (hBm.inter hP.compl)),
        inter_eq_left.mpr sdiff_subset,
        Measure.restrict_apply (hP.compl.diff (hBm.inter hP.compl)),
        inter_eq_left.mpr sdiff_subset] at h1
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [measureReal_sdiff inter_subset_right (hBm.inter hP.compl),
      measureReal_sdiff inter_subset_right (hBm.inter hP.compl)] at h_le_diff
    linarith
  have hle : |example61Mu.real B - example61Nu.real B| ≤ 2 / 3 := by
    have hmu_nonneg : 0 ≤ example61Mu.real (B ∩ example61PosSet) := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2 / 3) |>.mp heq with hpos | hneg
  · have hBP_eq : example61Mu.real (B ∩ example61PosSet) = 2 / 3 := by linarith
    have hBPc_eq : example61Mu.real (B ∩ example61PosSetᶜ) =
        example61Nu.real (B ∩ example61PosSetᶜ) := by linarith
    have hp23 : unitOpenTwoThirds ∈ B := by
      by_contra hnot
      have hsub : B ∩ example61PosSet ⊆ example61PosSet \ {unitOpenTwoThirds} := by
        rintro x ⟨hxB, hxP⟩; exact ⟨hxP, fun hxeq ↦ hnot (hxeq ▸ hxB)⟩
      have hdiff : example61Mu.real (example61PosSet \ {unitOpenTwoThirds}) = 1 / 6 := by
        have hmem23 : unitOpenTwoThirds ∈ example61PosSet := by
          simp [example61PosSet, unitOpenTwoThirds]; norm_num
        rw [measureReal_sdiff (singleton_subset_iff.mpr hmem23)
          (measurableSet_singleton _), measureReal_def, example61Mu_posSet,
          ENNReal.toReal_ofReal (by norm_num), measureReal_def,
          example61Mu_singleton_twoThirds, ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have hle' := measureReal_mono hsub (μ := example61Mu)
      linarith
    rw [Metric.isOpen_iff] at hB
    obtain ⟨r, hr0, hr_sub⟩ := hB unitOpenTwoThirds hp23
    set δ := min (r / 2) (1 / 6)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ1 : δ < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨hJ_sub, hJ_mu, hJ_nu⟩ := example61_open_interval_right hδ0 hδ1
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (2 / 3 : ℝ) (2 / 3 + δ)
    have hJ_in_B : J ⊆ B ∩ example61PosSetᶜ := by
      refine subset_inter (fun x hx ↦ hr_sub ?_) hJ_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(x : ℝ) - 2 / 3| < r
      rw [abs_of_pos (sub_pos.mpr hx.1)]
      have hle_r : δ ≤ r / 2 := min_le_left _ _
      linarith [hx.2]
    have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage measurable_subtype_coe
    have hdiff_sub : (B ∩ example61PosSetᶜ) \ J ⊆ example61PosSetᶜ :=
      sdiff_subset.trans inter_subset_right
    have h_le_diff : example61Mu.real ((B ∩ example61PosSetᶜ) \ J) ≤
        example61Nu.real ((B ∩ example61PosSetᶜ) \ J) := by
      have h1 : (example61Mu.restrict example61PosSetᶜ) ((B ∩ example61PosSetᶜ) \ J) ≤
          (example61Nu.restrict example61PosSetᶜ) ((B ∩ example61PosSetᶜ) \ J) :=
        example61_isHahnDecomposition.le_on _
      rw [Measure.restrict_apply ((hBm.inter hP.compl).diff hJ_meas),
        inter_eq_left.mpr hdiff_sub,
        Measure.restrict_apply ((hBm.inter hP.compl).diff hJ_meas),
        inter_eq_left.mpr hdiff_sub] at h1
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [measureReal_sdiff hJ_in_B hJ_meas, measureReal_sdiff hJ_in_B hJ_meas] at h_le_diff
    linarith
  · have hmu_nonneg : 0 ≤ example61Mu.real (B ∩ example61PosSet) := measureReal_nonneg
    have hmu_Pc_nonneg : 0 ≤ example61Mu.real (B ∩ example61PosSetᶜ) := measureReal_nonneg
    have hBP_zero : example61Mu.real (B ∩ example61PosSet) = 0 := by linarith
    have hBPc_diff : example61Nu.real (B ∩ example61PosSetᶜ) -
        example61Mu.real (B ∩ example61PosSetᶜ) = 2 / 3 := by linarith
    have hBPc_mu_le : example61Mu.real (B ∩ example61PosSetᶜ) ≤ 1 / 3 := by
      calc example61Mu.real (B ∩ example61PosSetᶜ)
          ≤ example61Mu.real example61PosSetᶜ := measureReal_mono inter_subset_right
        _ = 1 / 3 := hmu_Pc
    have hp13 : unitOpenOneThird ∈ B := by
      by_contra hnot
      -- Since `μRaw` dominates `½ νRaw` away from `{1/3}`, `ν(B ∩ Pᶜ) ≤ 2 μ(B ∩ Pᶜ)`.
      have hpos_nu : 2 / 3 ≤ example61Mu.real (B ∩ example61PosSetᶜ) := by
        have hmu_ge : example61Nu (B ∩ example61PosSetᶜ) ≤
            2 * example61Mu (B ∩ example61PosSetᶜ) := by
          rw [example61Mu_apply (hBm.inter hP.compl), example61Nu_apply (hBm.inter hP.compl),
            example61MuRaw_apply, example61NuRaw_apply]
          have hdir13 : Measure.dirac (1 / 3 : ℝ) (Subtype.val '' (B ∩ example61PosSetᶜ)) = 0 := by
            rw [Measure.dirac_apply' _
              (unitOpen_meas_emb.measurableSet_image.mpr (hBm.inter hP.compl)),
              indicator_of_notMem]
            rintro ⟨x, hx, hxval⟩
            have hxeq : x = unitOpenOneThird := Subtype.ext (by
              have hval : (unitOpenOneThird : ℝ) = 1 / 3 := rfl
              exact hxval.trans hval.symm)
            exact hnot (hxeq ▸ hx.1)
          rw [hdir13, mul_zero, add_zero]
          have hvol_sub :
              volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) (1 / 3)) +
                volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (2 / 3 : ℝ) 1) ≤
              volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) 1) := by
            have hdisj_i :
                Disjoint (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) (1 / 3))
                  (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (2 / 3 : ℝ) 1) :=
              Disjoint.mono inter_subset_right inter_subset_right
                (disjoint_iff_forall_ne.mpr fun a ha b hb ↦ by linarith [ha.2, hb.1])
            rw [← measure_union hdisj_i
              ((unitOpen_meas_emb.measurableSet_image.mpr (hBm.inter hP.compl)).inter
                measurableSet_Ioo)]
            refine measure_mono (union_subset ?_ ?_)
            · exact inter_subset_inter_right _ (Ioo_subset_Ioo_right (by norm_num))
            · exact inter_subset_inter_right _ (Ioo_subset_Ioo_left (by norm_num))
          calc volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) (1 / 3)) +
                  volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (2 / 3 : ℝ) 1)
              ≤ volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) 1) := hvol_sub
            _ = 2 * (ENNReal.ofReal (1 / 2) *
                  volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) 1)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
                norm_num
            _ ≤ 2 * (ENNReal.ofReal (1 / 2) *
                  volume (Subtype.val '' (B ∩ example61PosSetᶜ) ∩ Ioo (0 : ℝ) 1) +
                  ENNReal.ofReal (1 / 2) *
                    Measure.dirac (2 / 3 : ℝ) (Subtype.val '' (B ∩ example61PosSetᶜ))) := by
                gcongr; exact le_self_add
        have hreal : (example61Nu (B ∩ example61PosSetᶜ)).toReal ≤
            (2 * example61Mu (B ∩ example61PosSetᶜ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hmu_ge
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def] at hreal
        linarith
      linarith
    rw [Metric.isOpen_iff] at hB
    obtain ⟨r, hr0, hr_sub⟩ := hB unitOpenOneThird hp13
    set δ := min (r / 2) (1 / 6 : ℝ)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ1 : δ < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨hJ_sub, hJ_mu, _⟩ := example61_open_interval_left hδ0 hδ1
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (1 / 3 : ℝ) (1 / 3 + δ)
    have hJ_in_B : J ⊆ B ∩ example61PosSet := by
      refine subset_inter (fun x hx ↦ hr_sub ?_) hJ_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(x : ℝ) - 1 / 3| < r
      rw [abs_of_pos (sub_pos.mpr hx.1)]
      have hle_r : δ ≤ r / 2 := min_le_left _ _
      linarith [hx.2]
    have hle' := measureReal_mono hJ_in_B (μ := example61Mu)
    linarith

/-- No closed subset `F ⊂ (0, 1)` attains the
total variation distance (`2 * |μ(F) - ν(F)| < 4 / 3`, equivalently `|μ(F) - ν(F)| < 2 / 3`). -/
theorem example61_not_attained_isClosed {F : Set UnitOpen} (hF : IsClosed F) :
    |example61Mu.real F - example61Nu.real F| < 2 / 3 := by
  have hFc : IsOpen Fᶜ := hF.isOpen_compl
  have h1 := measureReal_add_measureReal_compl (μ := example61Mu) hF.measurableSet
  have h2 := measureReal_add_measureReal_compl (μ := example61Nu) hF.measurableSet
  rw [probReal_univ] at h1 h2
  have heq : |example61Mu.real F - example61Nu.real F| =
      |example61Mu.real Fᶜ - example61Nu.real Fᶜ| := by
    rw [← abs_neg]
    congr 1; linarith
  rw [heq]
  exact example61_not_attained_isOpen hFc

/-- No continuous function
`f : (0, 1) → [-1, 1]` attains the total variation integral supremum `tvIntegralSup 1 μ ν = 4 / 3`.
-/
theorem example61_not_attained_continuous {f : UnitOpen → ℝ}
    (hf_cont : Continuous f) (hf_bdd : MemMeasurableIcc 1 f) :
    |∫ x, f x ∂example61Mu - ∫ x, f x ∂example61Nu| < 4 / 3 := by
  have hf_le1 : ∀ x, f x ≤ 1 := fun x ↦ (hf_bdd.2 x).2
  have hf_ge1 : ∀ x, -1 ≤ f x := fun x ↦ (hf_bdd.2 x).1
  have hint_mu : Integrable f example61Mu :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩)
  have hint_nu : Integrable f example61Nu :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩)
  have hP := measurableSet_example61PosSet
  have hmu_P : example61Mu.real example61PosSet = 2 / 3 := by
    rw [measureReal_def, example61Mu_posSet, ENNReal.toReal_ofReal (by norm_num)]
  have hnu_Pc : example61Nu.real example61PosSetᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Nu) hP
    rw [probReal_univ] at h1
    have h2 : example61Nu.real example61PosSet = 0 := by
      rw [measureReal_def, example61Nu_posSet, ENNReal.toReal_zero]
    linarith
  have hmu_Pc : example61Mu.real example61PosSetᶜ = 1 / 3 := by
    have h1 := measureReal_add_measureReal_compl (μ := example61Mu) hP
    rw [probReal_univ] at h1
    linarith
  have hnu_P_zero : example61Nu.restrict example61PosSet = 0 := by
    rw [Measure.restrict_eq_zero]; exact example61Nu_posSet
  have h_pos_bound : ∫ x in example61PosSet, f x ∂example61Mu ≤ 2 / 3 := by
    calc ∫ x in example61PosSet, f x ∂example61Mu
        ≤ ∫ _ in example61PosSet, (1 : ℝ) ∂example61Mu :=
          setIntegral_mono_on hint_mu.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hP fun x _ ↦ hf_le1 x
      _ = 2 / 3 := by simp [hmu_P]
  have h_neg_bound : -2 / 3 ≤ ∫ x in example61PosSet, f x ∂example61Mu := by
    calc -2 / 3 = ∫ _ in example61PosSet, (-1 : ℝ) ∂example61Mu := by simp [hmu_P]; ring
      _ ≤ ∫ x in example61PosSet, f x ∂example61Mu :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint_mu.integrableOn
            hP fun x _ ↦ hf_ge1 x
  -- On `Pᶜ`, `ρ = ν|_{Pᶜ} - μ|_{Pᶜ}` is a nonnegative finite measure of total mass `2 / 3`.
  set ρ := example61Nu.restrict example61PosSetᶜ - example61Mu.restrict example61PosSetᶜ
  have hρ_add : ρ + example61Mu.restrict example61PosSetᶜ = example61Nu.restrict example61PosSetᶜ :=
    Measure.sub_add_cancel_of_le example61_isHahnDecomposition.le_on
  have hρ_fin : IsFiniteMeasure ρ :=
    ⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top _ _)⟩
  have hρ_univ : ρ.real univ = 2 / 3 := by
    have h1 : (ρ + example61Mu.restrict example61PosSetᶜ).real univ =
        (example61Nu.restrict example61PosSetᶜ).real univ := congrArg (fun m ↦ m.real univ) hρ_add
    rw [measureReal_add_apply] at h1
    simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h1
    rw [← measureReal_def, ← measureReal_def, ← measureReal_def, hmu_Pc, hnu_Pc] at h1
    linarith
  have h_diff_ρ :
      ∫ x in example61PosSetᶜ, f x ∂example61Nu - ∫ x in example61PosSetᶜ, f x ∂example61Mu =
        ∫ x, f x ∂ρ := by
    have h1 : ∫ x, f x ∂(ρ + example61Mu.restrict example61PosSetᶜ) =
        ∫ x in example61PosSetᶜ, f x ∂example61Nu := by rw [hρ_add]
    have hint_ρ : Integrable f ρ :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩)
    rw [integral_add_measure hint_ρ hint_mu.integrableOn] at h1
    linarith
  have h_ρ_upper : ∫ x, f x ∂ρ ≤ 2 / 3 := by
    calc ∫ x, f x ∂ρ ≤ ∫ _, (1 : ℝ) ∂ρ :=
          integral_mono (Integrable.of_bound hf_cont.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩))
            (integrable_const (1 : ℝ)) hf_le1
      _ = 2 / 3 := by simp [hρ_univ]
  have h_ρ_lower : -2 / 3 ≤ ∫ x, f x ∂ρ := by
    calc -2 / 3 = ∫ _, (-1 : ℝ) ∂ρ := by simp [hρ_univ]; ring
      _ ≤ ∫ x, f x ∂ρ :=
          integral_mono (integrable_const (-1 : ℝ))
            (Integrable.of_bound hf_cont.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩))
            hf_ge1
  have hsplit_mu : ∫ x, f x ∂example61Mu =
      ∫ x in example61PosSet, f x ∂example61Mu + ∫ x in example61PosSetᶜ, f x ∂example61Mu :=
    (integral_add_compl hP hint_mu).symm
  have hsplit_nu : ∫ x, f x ∂example61Nu = ∫ x in example61PosSetᶜ, f x ∂example61Nu := by
    rw [← integral_add_compl hP hint_nu, hnu_P_zero, integral_zero_measure, zero_add]
  have hle : |∫ x, f x ∂example61Mu - ∫ x, f x ∂example61Nu| ≤ 4 / 3 := by
    rw [abs_le]; constructor <;> linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hint_ρ : Integrable f ρ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨hf_ge1 x, hf_le1 x⟩)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4 / 3) |>.mp heq with hpos | hneg
  · have hP_eq : ∫ x in example61PosSet, f x ∂example61Mu = 2 / 3 := by linarith
    have hρ_eq : ∫ x, f x ∂ρ = -2 / 3 := by linarith
    have h_ae_P : (fun x ↦ (1 : ℝ) - f x) =ᵐ[example61Mu.restrict example61PosSet] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_le1 x))
        ((integrableOn_const (hs := measure_ne_top _ _)).sub hint_mu.integrableOn)]
      rw [integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hint_mu.integrableOn]
      simp [hmu_P, hP_eq]
    have hfp23 : f unitOpenTwoThirds = 1 := by
      have hnot_zero : (example61Mu.restrict example61PosSet) {unitOpenTwoThirds} ≠ 0 := by
        have h23_in : unitOpenTwoThirds ∈ example61PosSet := by
          simp [example61PosSet, unitOpenTwoThirds]; norm_num
        rw [Measure.restrict_apply (measurableSet_singleton _),
          singleton_inter_of_mem h23_in, example61Mu_singleton_twoThirds]
        positivity
      have hpt : (1 : ℝ) - f unitOpenTwoThirds = 0 := by
        by_contra hne
        have hsub : {x : UnitOpen | (1 : ℝ) - f x ≠ 0} ⊇ {unitOpenTwoThirds} :=
          singleton_subset_iff.mpr hne
        exact hnot_zero (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp h_ae_P)) bot_le)
      linarith
    have h_ae_ρ : (fun x ↦ f x + 1) =ᵐ[ρ] 0 := by
      change (f + fun _ ↦ (1 : ℝ)) =ᵐ[ρ] 0
      rw [← integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ by dsimp; linarith [hf_ge1 x])
        (hint_ρ.add (integrable_const (1 : ℝ)))]
      simp only [Pi.add_apply]
      rw [integral_add hint_ρ (integrable_const (1 : ℝ))]
      simp [hρ_univ, hρ_eq]; ring
    have h_cont_at :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := unitOpenTwoThirds)) (1 : ℝ) zero_lt_one
    obtain ⟨r, hr0, hr_ball⟩ := h_cont_at
    set δ := min (r / 2) (1 / 6 : ℝ)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ1 : δ < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨hJ_sub, hJ_mu, hJ_nu⟩ := example61_open_interval_right hδ0 hδ1
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (2 / 3 : ℝ) (2 / 3 + δ)
    have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage measurable_subtype_coe
    have hJ_pos_f : ∀ x ∈ J, 0 < f x := by
      intro x hx
      have hdist : dist x unitOpenTwoThirds < r := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(x : ℝ) - 2 / 3| < r
        rw [abs_of_pos (sub_pos.mpr hx.1)]
        have hle_r : δ ≤ r / 2 := min_le_left _ _
        linarith [hx.2]
      have hfdist := hr_ball hdist
      rw [Real.dist_eq, hfp23, abs_sub_lt_iff] at hfdist
      linarith [hfdist.2]
    have hJ_sub_null : J ⊆ {x : UnitOpen | f x + 1 ≠ 0} := fun x hx h0 ↦ by
      have := hJ_pos_f x hx; linarith
    have hJ_ρ_zero : ρ J = 0 :=
      le_antisymm ((measure_mono hJ_sub_null).trans_eq (ae_iff.mp h_ae_ρ)) bot_le
    have hJ_ρ_real : ρ.real J = δ / 2 := by
      have h1 : (ρ + example61Mu.restrict example61PosSetᶜ).real J =
          (example61Nu.restrict example61PosSetᶜ).real J := congrArg (fun m ↦ m.real J) hρ_add
      have hJ_sub' : J ⊆ example61PosSetᶜ := hJ_sub
      rw [measureReal_add_apply] at h1
      simp only [measureReal_def, Measure.restrict_apply hJ_meas] at h1
      rw [← measureReal_def, ← measureReal_def, ← measureReal_def,
        inter_eq_left.mpr hJ_sub', hJ_mu, hJ_nu] at h1
      linarith
    rw [measureReal_def, hJ_ρ_zero, ENNReal.toReal_zero] at hJ_ρ_real
    linarith
  · have hP_eq : ∫ x in example61PosSet, f x ∂example61Mu = -2 / 3 := by linarith
    have h_ae_P : (fun x ↦ f x + 1) =ᵐ[example61Mu.restrict example61PosSet] 0 := by
      change (f + fun _ ↦ (1 : ℝ)) =ᵐ[example61Mu.restrict example61PosSet] 0
      rw [← integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ by dsimp; linarith [hf_ge1 x])
        (hint_mu.integrableOn.add (integrableOn_const (hs := measure_ne_top _ _)))]
      simp only [Pi.add_apply]
      rw [integral_add hint_mu.integrableOn (integrableOn_const (hs := measure_ne_top _ _))]
      simp [hmu_P, hP_eq]; ring
    have hρ_eq : ∫ x, f x ∂ρ = 2 / 3 := by linarith
    have h_ae_ρ : (fun x ↦ (1 : ℝ) - f x) =ᵐ[ρ] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_le1 x))
        ((integrable_const (1 : ℝ)).sub hint_ρ)]
      rw [integral_sub (integrable_const (1 : ℝ)) hint_ρ]
      simp [hρ_univ, hρ_eq]
    have hfp13 : f unitOpenOneThird = 1 := by
      have hnot_zero : ρ {unitOpenOneThird} ≠ 0 := by
        have h1 : (ρ + example61Mu.restrict example61PosSetᶜ) {unitOpenOneThird} =
            (example61Nu.restrict example61PosSetᶜ) {unitOpenOneThird} :=
          congrArg (fun m ↦ m {unitOpenOneThird}) hρ_add
        have hmu13 : example61Mu {unitOpenOneThird} = 0 := by
          rw [example61Mu_apply (measurableSet_singleton _), image_singleton, example61MuRaw_apply]
          have hvol : volume ({(unitOpenOneThird : ℝ)} ∩ Ioo (0 : ℝ) 1) = 0 :=
            le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_singleton) bot_le
          have hnot23 : (unitOpenOneThird : ℝ) ≠ 2 / 3 := by
            simp [unitOpenOneThird]; norm_num
          rw [hvol, mul_zero, zero_add,
            Measure.dirac_apply' (2 / 3 : ℝ) (measurableSet_singleton _),
            indicator_of_notMem (by simp [hnot23.symm]), mul_zero]
        have h13_in : unitOpenOneThird ∈ example61PosSetᶜ := by
          simp [example61PosSet, unitOpenOneThird]
        rw [add_apply, Measure.restrict_apply (measurableSet_singleton _),
          singleton_inter_of_mem h13_in, hmu13, add_zero,
          Measure.restrict_apply (measurableSet_singleton _),
          singleton_inter_of_mem h13_in,
          example61Nu_singleton_oneThird] at h1
        rw [h1]; positivity
      have hpt : (1 : ℝ) - f unitOpenOneThird = 0 := by
        by_contra hne
        have hsub : {x : UnitOpen | (1 : ℝ) - f x ≠ 0} ⊇ {unitOpenOneThird} :=
          singleton_subset_iff.mpr hne
        exact hnot_zero (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp h_ae_ρ)) bot_le)
      linarith
    have h_cont_at :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := unitOpenOneThird)) (1 : ℝ) zero_lt_one
    obtain ⟨r, hr0, hr_ball⟩ := h_cont_at
    set δ := min (r / 2) (1 / 6 : ℝ)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ1 : δ < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨hJ_sub, hJ_mu, _⟩ := example61_open_interval_left hδ0 hδ1
    let J : Set UnitOpen := (Subtype.val : UnitOpen → ℝ) ⁻¹' Ioo (1 / 3 : ℝ) (1 / 3 + δ)
    have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage measurable_subtype_coe
    have hJ_pos_f : ∀ x ∈ J, 0 < f x := by
      intro x hx
      have hdist : dist x unitOpenOneThird < r := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(x : ℝ) - 1 / 3| < r
        rw [abs_of_pos (sub_pos.mpr hx.1)]
        have hle_r : δ ≤ r / 2 := min_le_left _ _
        linarith [hx.2]
      have hfdist := hr_ball hdist
      rw [Real.dist_eq, hfp13, abs_sub_lt_iff] at hfdist
      linarith [hfdist.2]
    have hJ_sub_null : J ⊆ {x : UnitOpen | f x + 1 ≠ 0} := fun x hx h0 ↦ by
      have := hJ_pos_f x hx; linarith
    have hJ_mu_zero : example61Mu J = 0 := by
      have h1 : (example61Mu.restrict example61PosSet) J = 0 :=
        le_antisymm ((measure_mono hJ_sub_null).trans_eq (ae_iff.mp h_ae_P)) bot_le
      have hJ_sub' : J ⊆ example61PosSet := hJ_sub
      rwa [Measure.restrict_apply hJ_meas, inter_eq_left.mpr hJ_sub'] at h1
    rw [measureReal_def, hJ_mu_zero, ENNReal.toReal_zero] at hJ_mu
    linarith

end Example61

/-! ### 2. Compiling Counterexamples for Unguarded Statements in `arXiv:2102.05840` -/

section SourceErrataCounterexamples

/-- Counterexample to unguarded vague convergence transfer to `C₀(ℕ)`:
On discrete `ℕ` (a second-countable locally compact Hausdorff space, hence σ-compact LCH), the
measures `ν_n = n · δ_n` converge vaguely to `0` (`TendstoVague ν 0`), yet for `g(m) = 1 / (m + 1)`
(`VanishesAtInfty g`), `∫ g dν_n = n / (n + 1) → 1 ≠ 0`. Thus uniform mass boundedness
`∃ C, ∀ n, ν n univ ≤ C` cannot be omitted. -/
theorem erratum_prop32_unbounded_vague_counterexample :
    ∃ (ν : ℕ → Measure ℕ) (g : ℕ → ℝ),
      (∀ n, IsFiniteMeasure (ν n)) ∧
      TendstoVague ν 0 ∧
      VanishesAtInfty g ∧
      Tendsto (fun n ↦ ∫ x, g x ∂(ν n)) atTop (𝓝 1) := by
  refine ⟨fun n ↦ (n : ℝ≥0∞) • Measure.dirac n, fun m ↦ 1 / (m + 1 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro n; exact ⟨by simp⟩
  · intro f hf
    have : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • Measure.dirac n) := fun n ↦ ⟨by simp⟩
    rw [hf.tendstoExtendedIntegral_iff_tendsto_integral, integral_zero_measure]
    have hK_comp : IsCompact (tsupport f) := hf.2
    obtain ⟨N, hN⟩ := hK_comp.bddAbove.exists_ge 0
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
    have hnot : n ∉ tsupport f := fun hmem ↦ by
      have := hN.2 n hmem; omega
    rw [integral_smul_measure, integral_dirac, image_eq_zero_of_notMem_tsupport hnot,
      smul_zero]
  · refine ⟨continuous_of_discreteTopology, fun a ha ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / a)
    have hsub : (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) ⁻¹' (Iic (-a) ∪ Ici a) ⊆ Iic N := by
      intro m hm
      rw [mem_Iic]
      rcases hm with hle | hge
      · exfalso
        have h1 : 1 / ((m : ℝ) + 1) ≤ -a := hle
        have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      · have hge' : a ≤ 1 / ((m : ℝ) + 1) := hge
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : a * ((m : ℝ) + 1) ≤ 1 := (le_div_iff₀ hm1).mp hge'
        have h2 : (m : ℝ) + 1 ≤ 1 / a := (le_div_iff₀' ha).mpr h1
        have h3 : (m : ℝ) ≤ (N : ℝ) := by linarith
        exact Nat.cast_le.mp h3
    exact (finite_Iic N).isCompact.of_isClosed_subset (isClosed_discrete _) hsub
  · have hsimp : (fun n : ℕ ↦ ∫ x, (1 / (x + 1 : ℝ)) ∂((n : ℝ≥0∞) • Measure.dirac n)) =
        fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ) := by
      ext n
      rw [integral_smul_measure, ENNReal.toReal_natCast, integral_dirac, smul_eq_mul,
        mul_one_div]
    rw [hsimp]
    have hrew : (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) =
        fun n : ℕ ↦ 1 - 1 / (n + 1 : ℝ) := by
      ext n; have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [hrew]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0

/-- Counterexample to closed-bounded Portmanteau upper bound on non-proper metric spaces:
On the complete separable Hilbert sequence space `E = lp (fun _ : ℕ ↦ ℝ) 2`, the standard basis
vectors `e_n = lp.single 2 n 1` satisfy `1 ≤ dist (e_m) (e_n)` for `m ≠ n`, so `A = range e` is
closed and bounded, and `ν_n = δ_{e_n}` converges vaguely to `0` (`TendstoVague ν 0`), yet
`ν_n(A) = 1` for every `n` while `0(A) = 0`. Thus the Heine–Borel property (`ProperSpace X`)
cannot be omitted. -/
theorem erratum_lem36_non_proper_hilbert_counterexample :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let : MeasurableSpace E := borel E
    let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
    let ν : ℕ → Measure E := fun n ↦ Measure.dirac (e n)
    let A : Set E := Set.range e
    IsClosed A ∧ Bornology.IsBounded A ∧
      TendstoVague ν 0 ∧
      (∀ n, ν n A = 1) ∧
      (0 : Measure E) A = 0 := by
  intro E _instMeas e ν A
  have : BorelSpace E := ⟨rfl⟩
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hdist_ne : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (e m) (e n) := by
    intro m n hmn
    have hcoord := lp.norm_apply_le_norm hp (e m - e n) m
    have hval : ((e m - e n : E) : ℕ → ℝ) m = 1 := by
      simp [e, lp.single_apply, hmn]
    rw [hval, Real.norm_eq_abs, abs_one] at hcoord
    rwa [dist_eq_norm]
  have hclosed : IsClosed A := by
    rw [isClosed_iff_clusterPt]
    intro x hx
    rw [clusterPt_principal_iff] at hx
    obtain ⟨y, hy_ball, hy_A⟩ := hx (Metric.ball x (1 / 2)) (Metric.ball_mem_nhds x (by norm_num))
    obtain ⟨n, rfl⟩ := hy_A
    by_cases hxn : x = e n
    · exact ⟨n, hxn.symm⟩
    · exfalso
      set r := min (dist x (e n)) (1 / 2)
      have hr0 : 0 < r := lt_min (dist_pos.mpr hxn) (by norm_num)
      obtain ⟨z, hz_ball, hz_A⟩ := hx (Metric.ball x r) (Metric.ball_mem_nhds x hr0)
      obtain ⟨m, rfl⟩ := hz_A
      have hmn : m ≠ n := fun h ↦ by
        rw [h, Metric.mem_ball, dist_comm] at hz_ball
        exact lt_irrefl _ (hz_ball.trans_le (min_le_left _ _))
      have hd1 := hdist_ne hmn
      have hd_tri : dist (e m) (e n) ≤ dist (e m) x + dist x (e n) := dist_triangle _ _ _
      rw [Metric.mem_ball] at hy_ball hz_ball
      rw [dist_comm] at hy_ball
      have hz_lt : dist (e m) x < 1 / 2 :=
        hz_ball.trans_le (min_le_right _ _)
      linarith
  have hbdd : Bornology.IsBounded A := by
    rw [Metric.isBounded_iff]
    refine ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hnorm : ∀ k : ℕ, ‖e k‖ = 1 := fun k ↦ by
      dsimp only [e]
      rw [lp.norm_single (by norm_num)]
      norm_num
    calc dist (e m) (e n) ≤ ‖e m‖ + ‖e n‖ := dist_le_norm_add_norm _ _
      _ = 1 + 1 := by rw [hnorm m, hnorm n]
      _ = 2 := by norm_num
  have hvague : TendstoVague ν 0 := by
    intro f hf
    rw [hf.tendstoExtendedIntegral_iff_tendsto_integral, integral_zero_measure]
    have hK_comp : IsCompact (tsupport f) := hf.2
    have hfin : {n : ℕ | e n ∈ tsupport f}.Finite := by
      by_contra hinf
      have hsub : e '' {n : ℕ | e n ∈ tsupport f} ⊆ tsupport f := by
        rintro _ ⟨n, hn, rfl⟩; exact hn
      have htot : TotallyBounded (e '' {n : ℕ | e n ∈ tsupport f}) :=
        hK_comp.totallyBounded.subset hsub
      rw [Metric.totallyBounded_iff] at htot
      obtain ⟨t, ht_fin, ht_cov⟩ := htot (1 / 2) (by norm_num)
      have : Infinite {n : ℕ | e n ∈ tsupport f} := Set.infinite_coe_iff.mpr hinf
      have : Finite t := ht_fin.to_subtype
      have hex_c : ∀ x : {n : ℕ | e n ∈ tsupport f},
          ∃ c : t, e x.1 ∈ Metric.ball c.1 (1 / 2) := fun x ↦ by
        have hmem := ht_cov ⟨x.1, x.2, rfl⟩
        rw [mem_iUnion₂] at hmem
        obtain ⟨c, hct, hcb⟩ := hmem
        exact ⟨⟨c, hct⟩, hcb⟩
      choose g hg using hex_c
      obtain ⟨x, y, hxy_ne, hgeq⟩ := Finite.exists_ne_map_eq_of_infinite g
      have hmn : x.1 ≠ y.1 := fun h ↦ hxy_ne (Subtype.ext h)
      have hd1 := hdist_ne hmn
      have hx_b := hg x
      have hy_b : e y.1 ∈ Metric.ball (g x).1 (1 / 2) := hgeq ▸ hg y
      rw [Metric.mem_ball] at hx_b hy_b
      have hd_tri := dist_triangle (e x.1) (g x).1 (e y.1)
      rw [dist_comm (e y.1) (g x).1] at hy_b
      linarith
    obtain ⟨N, hN⟩ := hfin.bddAbove.exists_ge 0
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
    have hnot : e n ∉ tsupport f := fun hmem ↦ by
      have := hN.2 n hmem; omega
    rw [integral_dirac, image_eq_zero_of_notMem_tsupport hnot]
  refine ⟨hclosed, hbdd, hvague, fun n ↦ Measure.dirac_apply_of_mem ⟨n, rfl⟩, rfl⟩

/-- Counterexample to closed-set setwise convergence without an excluded generic point:
On `CofiniteTopology ℕ` (`ℕ` equipped with the cofinite topology), singletons `{of k}` form a
pairwise disjoint family of nonempty closed sets such that every proper closed set meets at most
finitely many of them, yet convergence on all closed sets implies setwise convergence. -/
theorem erratum_thm28_cofinite_nat_counterexample :
    let X := CofiniteTopology ℕ
    let : MeasurableSpace X := borel X
    (∀ k : ℕ, IsClosed ({CofiniteTopology.of k} : Set X)) ∧
    (∀ F : Set X, IsClosed F → F ≠ univ →
      {k : ℕ | ({CofiniteTopology.of k} ∩ F).Nonempty}.Finite) ∧
    (∀ (ν : ℕ → Measure X) (μ : Measure X),
      (∀ n, IsFiniteMeasure (ν n)) → IsFiniteMeasure μ →
      TendstoSetFamily {F : Set X | IsClosed F} ν μ →
      TendstoSetwise ν μ) := by
  intro X
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Countable X :=
    ⟨fun x ↦ CofiniteTopology.of.symm x, fun _ _ h ↦ CofiniteTopology.of.symm.injective h⟩
  have hsing_closed : ∀ k : ℕ, IsClosed ({CofiniteTopology.of k} : Set X) := fun k ↦
    CofiniteTopology.isClosed_iff.mpr (Or.inr (Set.finite_singleton (CofiniteTopology.of k)))
  have hfin_meet : ∀ F : Set X, IsClosed F → F ≠ univ →
      {k : ℕ | ({CofiniteTopology.of k} ∩ F).Nonempty}.Finite := by
    intro F hF hne
    rcases CofiniteTopology.isClosed_iff.mp hF with huniv | hfin
    · exact absurd huniv hne
    · refine (hfin.preimage (fun _ _ _ _ h ↦ CofiniteTopology.of.injective h)).subset fun k hk ↦ ?_
      obtain ⟨x, hxk, hxF⟩ := hk
      rw [mem_singleton_iff] at hxk
      rwa [mem_preimage, ← hxk]
  refine ⟨hsing_closed, hfin_meet, ?_⟩
  intro ν μ hfin_ν hfin_μ hclosed
  have huniv : Tendsto (fun n ↦ ν n univ) atTop (𝓝 (μ univ)) :=
    hclosed univ isClosed_univ
  have hsing : ∀ k : ℕ, Tendsto (fun n ↦ ν n {CofiniteTopology.of k}) atTop
      (𝓝 (μ {CofiniteTopology.of k})) := fun k ↦
    hclosed {CofiniteTopology.of k} (hsing_closed k)
  rw [tendstoSetwise_iff_forall_measurableSet]
  intro A _
  have hmeas_nat : ∀ S : Set X, MeasurableSet S := fun S ↦ by
    rw [← biUnion_of_singleton S]
    exact MeasurableSet.biUnion (to_countable S) fun x _ ↦
      (CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton x))).measurableSet
  have hsum_enn : ∀ (ρ : Measure X) (S : Set X),
      ρ S = ∑' k : ℕ, ρ ({CofiniteTopology.of k} ∩ S) := fun ρ S ↦ by
    have hunion : (⋃ k : ℕ, {CofiniteTopology.of k} ∩ S) = S := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨CofiniteTopology.of.symm x, by simp, hx⟩⟩
    conv_lhs => rw [← hunion]
    exact measure_iUnion
      (fun i j hij ↦ Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_singleton.mpr fun h ↦ hij (CofiniteTopology.of.injective h)))
      (fun k ↦ (hsing_closed k).measurableSet.inter (hmeas_nat S))
  have hsum_real : ∀ (ρ : Measure X) [IsFiniteMeasure ρ] (S : Set X),
      Summable (fun k : ℕ ↦ ρ.real ({CofiniteTopology.of k} ∩ S)) ∧
        ρ.real S = ∑' k : ℕ, ρ.real ({CofiniteTopology.of k} ∩ S) := fun ρ _ S ↦ by
    have hne : ∀ k : ℕ, ρ ({CofiniteTopology.of k} ∩ S) ≠ ⊤ := fun _ ↦ measure_ne_top _ _
    have h1 := ENNReal.tsum_toReal_eq hne
    rw [← hsum_enn ρ S] at h1
    change ρ.real S = ∑' a : ℕ, ρ.real ({CofiniteTopology.of a} ∩ S) at h1
    refine ⟨?_, h1⟩
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at h1
    have h0 : ρ S = 0 := by
      have := congrArg ENNReal.ofReal h1
      simpa [ofReal_measureReal (measure_ne_top ρ S)] using this
    apply hnot
    have hzero_k : ∀ k : ℕ, ρ.real ({CofiniteTopology.of k} ∩ S) = 0 := fun k ↦ by
      rw [measureReal_def, le_antisymm ((measure_mono inter_subset_right).trans_eq h0) bot_le,
        ENNReal.toReal_zero]
    simp_rw [hzero_k]
    exact summable_zero
  -- Apply discrete Scheffé convergence on `ℕ`
  let u : ℕ → ℕ → ℝ := fun n k ↦ (ν n).real {CofiniteTopology.of k}
  let v : ℕ → ℝ := fun k ↦ μ.real {CofiniteTopology.of k}
  have hu_summ : ∀ n, Summable (u n) := fun n ↦ by
    simpa only [u, inter_univ] using (hsum_real (ν n) univ).1
  have hv_summ : Summable v := by
    simpa only [v, inter_univ] using (hsum_real μ univ).1
  have hpt : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (v k)) := fun k ↦
    (tendsto_measure_iff_tendsto_measureReal {CofiniteTopology.of k}).mp (hsing k)
  have htot : Tendsto (fun n ↦ ∑' k, u n k) atTop (𝓝 (∑' k, v k)) := by
    have h1 : ∀ n, ∑' k, u n k = (ν n).real univ := fun n ↦ by
      simpa only [u, inter_univ] using (hsum_real (ν n) univ).2.symm
    have h2 : ∑' k, v k = μ.real univ := by
      simpa only [v, inter_univ] using (hsum_real μ univ).2.symm
    simp_rw [h1, h2]
    exact (tendsto_measure_iff_tendsto_measureReal univ).mp huniv
  have hscheffe : Tendsto (fun n ↦ ∑' k, |u n k - v k|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail_lim : Tendsto (fun N ↦ ∑' k, v (k + N)) atTop (𝓝 0) := by
      have hsub : ∀ N, ∑' k, v (k + N) = ∑' k, v k - ∑ k ∈ Finset.range N, v k := fun N ↦
        eq_sub_of_add_eq' (hv_summ.sum_add_tsum_nat_add N)
      simp_rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' k, v k)).sub hv_summ.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail_lim (ε / 5) (by positivity))
    have hN' : ∑' k, v (k + N) < ε / 5 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h1
      exact h1
    have hfin_lim : ∀ M : ℕ, Tendsto (fun n ↦ ∑ k ∈ Finset.range M, |u n k - v k|) atTop (𝓝 0) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        simpa [Finset.sum_range_succ] using
          ih.add (((hpt M).sub (tendsto_const_nhds (x := v M))).abs)
    filter_upwards [Metric.tendsto_nhds.mp (hfin_lim N) (ε / 5) (by positivity),
      Metric.tendsto_nhds.mp htot (ε / 5) (by positivity)] with n hn_fin hn_tot
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hn_fin
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
    rw [Real.dist_eq] at hn_tot
    have hsplit : ∑' k, |u n k - v k| =
        ∑ k ∈ Finset.range N, |u n k - v k| + ∑' k, |u n (k + N) - v (k + N)| :=
      ((hu_summ n).sub hv_summ).abs.sum_add_tsum_nat_add N |>.symm
    have htail_u_summ : Summable (fun k ↦ u n (k + N)) :=
      (hu_summ n).comp_injective (add_left_injective N)
    have htail_v_summ : Summable (fun k ↦ v (k + N)) :=
      hv_summ.comp_injective (add_left_injective N)
    have htail_abs_le : ∑' k, |u n (k + N) - v (k + N)| ≤
        ∑' k, u n (k + N) + ∑' k, v (k + N) := by
      rw [← htail_u_summ.tsum_add htail_v_summ]
      refine ((htail_u_summ.sub htail_v_summ).abs).tsum_le_tsum (fun k ↦ ?_)
        (htail_u_summ.add htail_v_summ)
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
    have htail_u_eq : ∑' k, u n (k + N) =
        (∑' k, u n k - ∑' k, v k) + (∑' k, v k - ∑ k ∈ Finset.range N, v k) +
          ∑ k ∈ Finset.range N, (v k - u n k) := by
      have huN := (hu_summ n).sum_add_tsum_nat_add N
      have hvN := hv_summ.sum_add_tsum_nat_add N
      rw [Finset.sum_sub_distrib]
      linarith
    have hsum_v_u : ∑ k ∈ Finset.range N, (v k - u n k) ≤
        ∑ k ∈ Finset.range N, |u n k - v k| :=
      Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq (abs_sub_comm _ _)
    have htot_diff : ∑' k, u n k - ∑' k, v k ≤ ε / 5 := (le_abs_self _).trans hn_tot.le
    have hv_tail_eq : ∑' k, v k - ∑ k ∈ Finset.range N, v k = ∑' k, v (k + N) :=
      sub_eq_of_eq_add' (hv_summ.sum_add_tsum_nat_add N).symm
    linarith
  have hdiff_le : ∀ n, |(ν n).real A - μ.real A| ≤ ∑' k, |u n k - v k| := fun n ↦ by
    rw [(hsum_real (ν n) A).2, (hsum_real μ A).2,
      ← (hsum_real (ν n) A).1.tsum_sub (hsum_real μ A).1]
    have habs_summ : Summable (fun k ↦ |u n k - v k|) := ((hu_summ n).sub hv_summ).abs
    calc |∑' k, ((ν n).real ({CofiniteTopology.of k} ∩ A) - μ.real ({CofiniteTopology.of k} ∩ A))|
        ≤ ∑' k, |(ν n).real ({CofiniteTopology.of k} ∩ A) - μ.real ({CofiniteTopology.of k} ∩ A)| :=
          norm_tsum_le_tsum_norm ((hsum_real (ν n) A).1.sub (hsum_real μ A).1).norm
      _ ≤ ∑' k, |u n k - v k| := by
          refine (((hsum_real (ν n) A).1.sub (hsum_real μ A).1).norm).tsum_le_tsum
            (fun k ↦ ?_) habs_summ
          by_cases hk : CofiniteTopology.of k ∈ A
          · simp [u, v, singleton_inter_of_mem hk]
          · simp [u, v, singleton_inter_of_notMem hk]
  have hlim_A : Tendsto (fun n ↦ |(ν n).real A - μ.real A|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscheffe
      (fun _ ↦ abs_nonneg _) hdiff_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hlim_A

/-- Counterexample on Zariski affine spaces over countable algebraically closed fields: over
`K = AlgebraicClosure (ZMod 2)`, every singleton `{x}` in `𝔸²_K = Fin 2 → K` is Zariski closed,
so convergence of probability measures on all Zariski closed sets implies total variation (hence
setwise and weak) convergence. -/
theorem erratum_zariski_countable_algClosed_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Countable K),
      let : TopologicalSpace (Fin 2 → K) := MvPolynomial.zariskiTopology (σ := Fin 2) (K := K)
      let : MeasurableSpace (Fin 2 → K) := borel (Fin 2 → K)
      (∀ x : Fin 2 → K, IsClosed ({x} : Set (Fin 2 → K))) ∧
      (∀ (ν : ℕ → Measure (Fin 2 → K)) (μ : Measure (Fin 2 → K)),
        (∀ n, IsProbabilityMeasure (ν n)) → IsProbabilityMeasure μ →
        TendstoSetFamily {F : Set (Fin 2 → K) | IsClosed F} ν μ →
        TendstoTV ν μ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  let Aff2 := Fin 2 → K
  let : TopologicalSpace Aff2 := MvPolynomial.zariskiTopology (σ := Fin 2) (K := K)
  let : MeasurableSpace Aff2 := borel Aff2
  have : BorelSpace Aff2 := ⟨rfl⟩
  have hcnt_K : Countable K := by
    rw [← Set.countable_univ_iff]
    have huniv : (Set.univ : Set K) = {x : K | IsAlgebraic (ZMod 2) x} := by
      ext x; simp [Algebra.IsAlgebraic.isAlgebraic]
    rw [huniv]
    exact Algebraic.countable (ZMod 2) K
  have hsing_closed : ∀ x : Aff2, IsClosed ({x} : Set Aff2) := fun x ↦ by
    rw [MvPolynomial.isClosed_iff_isAlgebraicSet]
    exact MvPolynomial.isAlgebraicSet_singleton x
  refine ⟨K, inferInstance, inferInstance, hcnt_K, hsing_closed, ?_⟩
  intro ν μ hprob_ν hprob_μ hclosed
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat Aff2
  let X := CofiniteTopology ℕ
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let i : Aff2 → X := fun x ↦ CofiniteTopology.of (e x)
  have hi_inj : Function.Injective i := fun a b hab ↦ he_inj (CofiniteTopology.of.injective hab)
  have hmeas_aff : ∀ S : Set Aff2, MeasurableSet S := fun S ↦ by
    rw [← biUnion_of_singleton S]
    exact MeasurableSet.biUnion (to_countable S) fun x _ ↦ (hsing_closed x).measurableSet
  have hi_meas : Measurable i := fun S _ ↦ hmeas_aff (i ⁻¹' S)
  let ν' : ℕ → Measure X := fun n ↦ (ν n).map i
  let μ' : Measure X := μ.map i
  have hclosed' : TendstoSetFamily {F : Set X | IsClosed F} ν' μ' := by
    intro F hF
    have hpre_closed : IsClosed (i ⁻¹' F) := by
      rcases CofiniteTopology.isClosed_iff.mp hF with huniv | hfin
      · rw [huniv, preimage_univ]; exact isClosed_univ
      · have hpre_fin : (i ⁻¹' F).Finite := hfin.preimage hi_inj.injOn
        rw [← biUnion_of_singleton (i ⁻¹' F)]
        exact hpre_fin.isClosed_biUnion fun x _ ↦ hsing_closed x
    dsimp only [ν', μ']
    simp_rw [Measure.map_apply hi_meas hF.measurableSet]
    exact hclosed (i ⁻¹' F) hpre_closed
  have hset' : TendstoSetwise ν' μ' :=
    (erratum_thm28_cofinite_nat_counterexample).2.2 ν' μ'
      (fun n ↦ inferInstance) inferInstance hclosed'
  have hsing_real : ∀ x : Aff2, Tendsto (fun n ↦ (ν n).real {x}) atTop (𝓝 (μ.real {x})) := by
    intro x
    have himg_meas : MeasurableSet (i '' ({x} : Set Aff2)) := by
      rw [image_singleton]
      exact (CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton _))).measurableSet
    have hlim_enn : Tendsto (fun n ↦ ν n {x}) atTop (𝓝 (μ {x})) := by
      have h1 := (tendstoSetwise_iff_forall_measurableSet_ennreal.mp hset')
        (i '' ({x} : Set Aff2)) himg_meas
      have hpre : i ⁻¹' (i '' ({x} : Set Aff2)) = {x} := hi_inj.preimage_image {x}
      dsimp only [ν', μ'] at h1
      simp_rw [Measure.map_apply hi_meas himg_meas, hpre] at h1
      exact h1
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top μ {x})).tendsto.comp hlim_enn
  -- Helper: on countable `Aff2`, `∑' x : Aff2, ρ.real {x} = 1` for every probability measure `ρ`.
  have hprob_tsum : ∀ (ρ : Measure Aff2) [IsProbabilityMeasure ρ],
      Summable (fun x : Aff2 ↦ ρ.real {x}) ∧ ∑' x : Aff2, ρ.real {x} = 1 := fun ρ _ ↦ by
    have h_enn : ∑' x : Aff2, ρ {x} = 1 := by
      have hunion : (⋃ x : Aff2, ({x} : Set Aff2)) = univ := by ext x; simp
      rw [← measure_univ (μ := ρ), ← hunion,
        measure_iUnion (fun _ _ h ↦ disjoint_singleton.mpr h) (fun x ↦ hmeas_aff {x})]
    have h1 := ENNReal.tsum_toReal_eq (fun x : Aff2 ↦ measure_ne_top ρ {x})
    rw [h_enn, ENNReal.toReal_one] at h1
    change 1 = ∑' a : Aff2, ρ.real {a} at h1
    refine ⟨?_, h1.symm⟩
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at h1
    norm_num at h1
  -- Reindex along `e : Aff2 ↪ ℕ` to apply discrete Scheffé convergence on `ℕ`.
  classical
  let u : ℕ → ℕ → ℝ := fun n k ↦
    if h : ∃ x : Aff2, e x = k then (ν n).real {Classical.choose h} else 0
  let v : ℕ → ℝ := fun k ↦
    if h : ∃ x : Aff2, e x = k then μ.real {Classical.choose h} else 0
  have hu_comp : ∀ n (x : Aff2), u n (e x) = (ν n).real {x} := fun n x ↦ by
    have hex : ∃ y : Aff2, e y = e x := ⟨x, rfl⟩
    simp only [u, hex, ↓reduceDIte]
    rw [he_inj (Classical.choose_spec hex)]
  have hv_comp : ∀ x : Aff2, v (e x) = μ.real {x} := fun x ↦ by
    have hex : ∃ y : Aff2, e y = e x := ⟨x, rfl⟩
    simp only [v, hex, ↓reduceDIte]
    rw [he_inj (Classical.choose_spec hex)]
  have hu_summ : ∀ n, Summable (u n) := fun n ↦ by
    rw [← Function.Injective.summable_iff he_inj fun k hk ↦ by
      have hnex : ¬ ∃ x : Aff2, e x = k := fun ⟨x, hx⟩ ↦ hk ⟨x, hx⟩
      simp only [u, hnex, ↓reduceDIte]]
    simpa only [Function.comp_def, hu_comp] using (hprob_tsum (ν n)).1
  have hv_summ : Summable v := by
    rw [← Function.Injective.summable_iff he_inj fun k hk ↦ by
      have hnex : ¬ ∃ x : Aff2, e x = k := fun ⟨x, hx⟩ ↦ hk ⟨x, hx⟩
      simp only [v, hnex, ↓reduceDIte]]
    simpa only [Function.comp_def, hv_comp] using (hprob_tsum μ).1
  have hu_tsum1 : ∀ n, ∑' k, u n k = 1 := fun n ↦ by
    rw [← Function.Injective.tsum_eq he_inj fun k hk ↦ by
      by_contra hnex
      have hnex' : ¬ ∃ x : Aff2, e x = k := fun ⟨x, hx⟩ ↦ hnex ⟨x, hx⟩
      exact hk (by simp only [u, hnex', ↓reduceDIte])]
    simp_rw [hu_comp]
    exact (hprob_tsum (ν n)).2
  have hv_tsum1 : ∑' k, v k = 1 := by
    rw [← Function.Injective.tsum_eq he_inj fun k hk ↦ by
      by_contra hnex
      have hnex' : ¬ ∃ x : Aff2, e x = k := fun ⟨x, hx⟩ ↦ hnex ⟨x, hx⟩
      exact hk (by simp only [v, hnex', ↓reduceDIte])]
    simp_rw [hv_comp]
    exact (hprob_tsum μ).2
  have hpt_nat : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (v k)) := fun k ↦ by
    by_cases hk : ∃ x : Aff2, e x = k
    · simp only [u, v, hk, ↓reduceDIte]
      exact hsing_real (Classical.choose hk)
    · simp only [u, v, hk, ↓reduceDIte]
      exact tendsto_const_nhds
  have htot_nat : Tendsto (fun n ↦ ∑' k, u n k) atTop (𝓝 (∑' k, v k)) := by
    simp_rw [hu_tsum1, hv_tsum1]
    exact tendsto_const_nhds
  -- Apply the same finite-tail Scheffé bound to `u` and `v`.
  have hscheffe_nat : Tendsto (fun n ↦ ∑' k, |u n k - v k|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail_lim : Tendsto (fun N ↦ ∑' k, v (k + N)) atTop (𝓝 0) := by
      have hsub : ∀ N, ∑' k, v (k + N) = ∑' k, v k - ∑ k ∈ Finset.range N, v k := fun N ↦
        eq_sub_of_add_eq' (hv_summ.sum_add_tsum_nat_add N)
      simp_rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' k, v k)).sub hv_summ.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail_lim (ε / 5) (by positivity))
    have hN' : ∑' k, v (k + N) < ε / 5 := by
      have h1 := hN N le_rfl
      have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by
        dsimp only [v]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ hv_nn _)] at h1
      exact h1
    have hfin_lim : ∀ M : ℕ, Tendsto (fun n ↦ ∑ k ∈ Finset.range M, |u n k - v k|) atTop (𝓝 0) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        simpa [Finset.sum_range_succ] using
          ih.add (((hpt_nat M).sub (tendsto_const_nhds (x := v M))).abs)
    filter_upwards [Metric.tendsto_nhds.mp (hfin_lim N) (ε / 5) (by positivity),
      Metric.tendsto_nhds.mp htot_nat (ε / 5) (by positivity)] with n hn_fin hn_tot
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hn_fin
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
    rw [Real.dist_eq] at hn_tot
    have hu_nn : ∀ k, 0 ≤ u n k := fun k ↦ by
      dsimp only [u]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by
      dsimp only [v]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have hsplit : ∑' k, |u n k - v k| =
        ∑ k ∈ Finset.range N, |u n k - v k| + ∑' k, |u n (k + N) - v (k + N)| :=
      ((hu_summ n).sub hv_summ).abs.sum_add_tsum_nat_add N |>.symm
    have htail_u_summ : Summable (fun k ↦ u n (k + N)) :=
      (hu_summ n).comp_injective (add_left_injective N)
    have htail_v_summ : Summable (fun k ↦ v (k + N)) :=
      hv_summ.comp_injective (add_left_injective N)
    have htail_abs_le : ∑' k, |u n (k + N) - v (k + N)| ≤
        ∑' k, u n (k + N) + ∑' k, v (k + N) := by
      rw [← htail_u_summ.tsum_add htail_v_summ]
      refine ((htail_u_summ.sub htail_v_summ).abs).tsum_le_tsum (fun k ↦ ?_)
        (htail_u_summ.add htail_v_summ)
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hu_nn _), abs_of_nonneg (hv_nn _)])
    have htail_u_eq : ∑' k, u n (k + N) =
        (∑' k, u n k - ∑' k, v k) + (∑' k, v k - ∑ k ∈ Finset.range N, v k) +
          ∑ k ∈ Finset.range N, (v k - u n k) := by
      have huN := (hu_summ n).sum_add_tsum_nat_add N
      have hvN := hv_summ.sum_add_tsum_nat_add N
      rw [Finset.sum_sub_distrib]
      linarith
    have hsum_v_u : ∑ k ∈ Finset.range N, (v k - u n k) ≤
        ∑ k ∈ Finset.range N, |u n k - v k| :=
      Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq (abs_sub_comm _ _)
    have htot_diff : ∑' k, u n k - ∑' k, v k ≤ ε / 5 := (le_abs_self _).trans hn_tot.le
    have hv_tail_eq : ∑' k, v k - ∑ k ∈ Finset.range N, v k = ∑' k, v (k + N) :=
      sub_eq_of_eq_add' (hv_summ.sum_add_tsum_nat_add N).symm
    linarith
  have haff_tsum : ∀ n, ∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})| =
      ∑' k, |u n k - v k| := fun n ↦ by
    rw [← Function.Injective.tsum_eq he_inj fun k hk ↦ by
      by_contra hnex
      have hnex' : ¬ ∃ x : Aff2, e x = k := fun ⟨x, hx⟩ ↦ hnex ⟨x, hx⟩
      exact hk (by simp only [u, v, hnex', ↓reduceDIte, sub_self, abs_zero])]
    simp_rw [hu_comp, hv_comp]
  have haff_lim : Tendsto (fun n ↦ ∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})|) atTop (𝓝 0) := by
    simp_rw [haff_tsum]; exact hscheffe_nat
  have hsup_le : ∀ n, etvIntegralSup 1 (ν n) μ ≤
      ENNReal.ofReal (∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})|) := by
    intro n
    rw [etvIntegralSup_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf_meas : Measurable f := hf.1
    have hf_le1 : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le.mpr (hf.2 x)
    have hint_ν : Integrable f (ν n) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_le1 x)
    have hint_μ : Integrable f μ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_le1 x)
    simp only [hint_ν, hint_μ, and_self, ↓reduceIte]
    have : MeasurableSingletonClass Aff2 := ⟨fun x ↦ hmeas_aff {x}⟩
    have hsum_int : ∀ (ρ : Measure Aff2) [IsProbabilityMeasure ρ], Integrable f ρ →
        ∫ x, f x ∂ρ = ∑' x : Aff2, f x * ρ.real {x} := fun ρ _ hint ↦ by
      have hρ_eq : ρ = Measure.sum (fun x : Aff2 ↦ ρ {x} • Measure.dirac x) := by
        refine Measure.ext fun S hS ↦ ?_
        rw [Measure.sum_apply _ hS]
        have hunion : (⋃ x : Aff2, ({x} ∩ S : Set Aff2)) = S := by ext y; simp
        conv_lhs => rw [← hunion]
        rw [measure_iUnion
          (fun _ _ h ↦ Disjoint.mono inter_subset_left inter_subset_left (disjoint_singleton.mpr h))
          (fun x ↦ (hmeas_aff {x}).inter hS)]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : x ∈ S <;> simp [smul_apply, Measure.dirac_apply' _ hS, hx]
      have hint' : Integrable f (Measure.sum (fun x : Aff2 ↦ ρ {x} • Measure.dirac x)) :=
        hρ_eq ▸ hint
      conv_lhs => rw [hρ_eq]
      rw [integral_sum_measure hint']
      refine tsum_congr fun x ↦ ?_
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def, mul_comm]
    rw [hsum_int (ν n) hint_ν, hsum_int μ hint_μ]
    have hsumm_ν : Summable (fun x : Aff2 ↦ f x * (ν n).real {x}) :=
      Summable.of_norm_bounded (hprob_tsum (ν n)).1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_left measureReal_nonneg (hf_le1 x)
    have hsumm_μ : Summable (fun x : Aff2 ↦ f x * μ.real {x}) :=
      Summable.of_norm_bounded (hprob_tsum μ).1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_left measureReal_nonneg (hf_le1 x)
    rw [← hsumm_ν.tsum_sub hsumm_μ]
    have hdiff_summ : Summable (fun x : Aff2 ↦ |((ν n).real {x}) - (μ.real {x})|) :=
      ((hprob_tsum (ν n)).1.sub (hprob_tsum μ).1).abs
    have hbound : |∑' x : Aff2, (f x * (ν n).real {x} - f x * μ.real {x})| ≤
        ∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})| := by
      calc |∑' x : Aff2, (f x * (ν n).real {x} - f x * μ.real {x})|
          ≤ ∑' x : Aff2, |f x * (ν n).real {x} - f x * μ.real {x}| :=
            norm_tsum_le_tsum_norm (hsumm_ν.sub hsumm_μ).norm
        _ ≤ ∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})| := by
            refine ((hsumm_ν.sub hsumm_μ).norm).tsum_le_tsum (fun x ↦ ?_) hdiff_summ
            rw [← mul_sub, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hf_le1 x)
    exact ENNReal.ofReal_le_ofReal hbound
  have henn_lim :
      Tendsto (fun n ↦ ENNReal.ofReal (∑' x : Aff2, |((ν n).real {x}) - (μ.real {x})|))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp haff_lim
  rw [tendstoTV_def]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn_lim
    (fun _ ↦ bot_le) hsup_le

/-- Counterexample to unbounded uniformly continuous / Hölder test suprema: without restricting
`M_γ(X)` (`|f(x)| ≤ γ`), the supremum of `|∫ f dμ - ∫ f dν|` over all uniformly continuous
functions is infinite whenever `μ ≠ ν` (`δ_1` vs `δ_0` on `ℝ`). -/
theorem erratum_thm210_unbounded_uniformlyContinuous_counterexample :
    let μ : Measure ℝ := Measure.dirac 1
    let ν : Measure ℝ := Measure.dirac 0
    ∀ C : ℝ, ∃ f : ℝ → ℝ,
      UniformContinuous f ∧
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| = |C| := by
  intro μ ν C
  refine ⟨fun x ↦ C * max 0 (min 1 x), ?_, ?_⟩
  · have h1 : LipschitzWith 1 (fun x : ℝ ↦ max 0 (min 1 x)) := by
      simpa using
        (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / (|C| + 1), by positivity, fun {x y} hxy ↦ ?_⟩
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have hlip : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ dist x y := by
      simpa [Real.dist_eq] using h1.dist_le_mul x y
    calc |C| * |max 0 (min 1 x) - max 0 (min 1 y)|
        ≤ (|C| + 1) * dist x y := by
          nlinarith [abs_nonneg C, dist_nonneg (x := x) (y := y)]
      _ < (|C| + 1) * (ε / (|C| + 1)) := by
          gcongr
      _ = ε := mul_div_cancel₀ _ (by positivity)
  · simp [μ, ν]

/-- On `CofiniteTopology ℕ`, every proper closed subset `F` is finite and hence contains no
infinite sequence of pairwise disjoint nonempty subsets (covering the literal subset-family reading
of Theorem 2.10 `\label{thm5}`). -/
theorem erratum_thm28_cofinite_nat_proper_closed_finite :
    let X := CofiniteTopology ℕ
    ∀ F : Set X, IsClosed F → F ≠ univ →
      F.Finite ∧
      ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ F) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)) := by
  intro X F hF hne
  have hfin : F.Finite := (CofiniteTopology.isClosed_iff.mp hF).resolve_left hne
  refine ⟨hfin, ?_⟩
  rintro ⟨B, hsub, hneB, hdisj⟩
  choose b hb using hneB
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne_ij
    exact Set.disjoint_left.mp (hdisj hne_ij) (hb i) (hij ▸ hb j)
  exact (Set.infinite_range_of_injective hinj)
    (hfin.subset (Set.range_subset_iff.mpr fun i ↦ hsub i (hb i)))

/-- Counterexample to Remark 2.5 (`main.tex:226-228`): on the non-proper metric space
`E = lp (fun _ : ℕ ↦ ℝ) 2`, the measures `ν_n = δ_{e_n}` converge vaguely to `0`, yet both
Theorem 2.3 `(III)` and `(IV)` fail on `A = Set.range e` because
`limsup_{n → ∞} ν_n(A) = 1 > 0 = 0(A) = 0(closure A)`. -/
theorem erratum_rem25_non_proper_vague_counterexample :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let : MeasurableSpace E := borel E
    let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
    let ν : ℕ → Measure E := fun n ↦ Measure.dirac (e n)
    TendstoVague ν 0 ∧
      ¬ ((∀ F : Set E, IsClosed F → Bornology.IsBounded F →
          Filter.limsup (fun n ↦ ν n F) atTop ≤ (0 : Measure E) F) ∧
        (∀ B : Set E, IsOpen B → Bornology.IsBounded B →
          (0 : Measure E) B ≤ Filter.liminf (fun n ↦ ν n B) atTop)) ∧
      ¬ (∀ S : Set E, MeasurableSet S → Bornology.IsBounded S →
          (0 : Measure E) (interior S) ≤ Filter.liminf (fun n ↦ ν n S) atTop ∧
            Filter.limsup (fun n ↦ ν n S) atTop ≤ (0 : Measure E) (closure S)) := by
  intro E _instMeas e ν
  let A : Set E := Set.range e
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨hclosed, hbdd, hvague, hνA, h0A⟩ := erratum_lem36_non_proper_hilbert_counterexample
  have hlimsup : Filter.limsup (fun n ↦ ν n A) atTop = 1 := by
    rw [show (fun n ↦ ν n A) = fun _ ↦ (1 : ℝ≥0∞) from funext hνA]
    exact Filter.limsup_const (1 : ℝ≥0∞)
  refine ⟨hvague, fun ⟨hIII, _⟩ ↦ ?_, fun hIV ↦ ?_⟩
  · have hle := hIII A hclosed hbdd
    rw [hlimsup, h0A] at hle
    simp at hle
  · have hle := (hIV A hclosed.measurableSet hbdd).2
    rw [hlimsup, hclosed.closure_eq, h0A] at hle
    simp at hle

end SourceErrataCounterexamples

end Papers.arxiv_2102_05840
