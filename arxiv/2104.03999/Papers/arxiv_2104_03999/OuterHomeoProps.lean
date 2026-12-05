module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.OuterHomeo

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Measure Preservation and Piecewise Affinity of `hCompLift` (Lemma 13 `(i)–(iv)`)

Formalization of Lemma 13 items `(i)–(iv)` (`arXiv:2104.03999`, Section 3.2) for `hCompLift F`
when `F ∈ InTildeF0`: Lebesgue measure preservation of `liftRep (hCompLift F)` on `[0, 1)`,
zero-preimage invariance, differentiability of `outerHomeo F` off `outerHomeoS F`, piecewise
affinity with nonzero slopes and continuity of `hCompLift F`, and `IsCircleLMPLift (hCompLift F)`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.outerHomeoS`: the turning-value set $S = \{0\} \cup F(T_{[0,1]})$.
- `Papers.arxiv_2104_03999.InTildeF0.liftRep_hCompLift_eq_outerHomeo`:
  `liftRep (hCompLift F) x = outerHomeo F (liftRep F x)`.
- `Papers.arxiv_2104_03999.InTildeF0.liftRep_hCompLift_eq_zero_iff`: Lemma 13 `(ii)`.
- `Papers.arxiv_2104_03999.InTildeF0.measurePreserving_liftRep_hCompLift`: Lemma 13 `(i)`.
- `Papers.arxiv_2104_03999.InTildeF0.isPiecewiseAffineLift_hCompLift`: Lemma 13 `(iii)`.
- `Papers.arxiv_2104_03999.InTildeF0.tendsto_hCompLift_one_left`: limit form of Lemma 13 `(iii)`.
- `Papers.arxiv_2104_03999.InTildeF0.isCircleLMPLift_hCompLift`: Lemma 13 `(iv)`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Lemma 13 items `(i)–(iv)`).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

/-- Turning-value set $S = \{0\} \cup F(T_{[0,1]}(\tilde F))$ appearing in Lemma 13. -/
noncomputable def outerHomeoS (F : ℝ → ℝ) : Set ℝ :=
  {0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)

lemma outerHomeoS_def (F : ℝ → ℝ) :
    outerHomeoS F = {0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1) := by
  rfl

namespace InTildeF0Data

section MeasureAndZeroPreimage

private lemma measurable_liftRep {F : ℝ → ℝ} (hF : Continuous F) : Measurable (liftRep F) := by
  have h : liftRep F = fun x ↦ Int.fract (F x) := funext fun x ↦ liftRep_def F x
  rw [h]
  exact measurable_fract.comp hF.measurable

/-- Continuity of `hCompLift F` directly from `InTildeF0Data F`. -/
theorem continuous_hCompLift_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    Continuous (hCompLift F) := by
  have heq1 : outerHomeoPeriodic F = periodicLiftExt (outerHomeo F) 1 :=
    funext (outerHomeoPeriodic_def F)
  have heq2 : hCompLift F = fun x ↦ outerHomeoPeriodic F (F x) := funext (hCompLift_def F)
  have hper : Continuous (outerHomeoPeriodic F) := by
    rw [heq1]
    exact continuous_periodicLiftExt D.continuous_outerHomeo_of_data.continuousOn (by simp)
  rw [heq2]
  exact hper.comp D.hcont

/-- On `ℝ`, `liftRep (hCompLift F) x = outerHomeo F (liftRep F x)`. -/
theorem liftRep_hCompLift_eq_outerHomeo {F : ℝ → ℝ} (D : InTildeF0Data F) (x : ℝ) :
    liftRep (hCompLift F) x = outerHomeo F (liftRep F x) := by
  have hx := liftRep_mem_Ico F x
  have hlo : 0 ≤ outerHomeo F (liftRep F x) :=
    outerHomeo_zero F ▸ (D.strictMonoOn_outerHomeo_of_data.monotoneOn
      ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hx) hx.1)
  have hhi : outerHomeo F (liftRep F x) < 1 :=
    outerHomeo_one F ▸ D.strictMonoOn_outerHomeo_of_data
      (Ico_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2
  rw [liftRep_def, hCompLift_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

/-- Lemma 13 `(ii)`: `(liftRep (hCompLift F))⁻¹({0}) = (liftRep F)⁻¹({0})`. -/
theorem liftRep_hCompLift_eq_zero_iff {F : ℝ → ℝ} (D : InTildeF0Data F) (x : ℝ) :
    liftRep (hCompLift F) x = 0 ↔ liftRep F x = 0 := by
  rw [D.liftRep_hCompLift_eq_outerHomeo x]
  have hx := Ico_subset_Icc_self (liftRep_mem_Ico F x)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, outerHomeo_zero]⟩
  by_contra hne
  have hlt := D.strictMonoOn_outerHomeo_of_data ⟨le_rfl, zero_le_one⟩ hx
    (lt_of_le_of_ne hx.1 (Ne.symm hne))
  rw [outerHomeo_zero, h] at hlt
  exact lt_irrefl 0 hlt

/-- For every `z : ℝ`, `(liftRep F)⁻¹({z}) ∩ [0, 1)` is finite (`F ∈ InTildeF0`). -/
theorem finite_preimage_liftRep_singleton {F : ℝ → ℝ} (D : InTildeF0Data F) (z : ℝ) :
    (liftRep F ⁻¹' {z} ∩ Set.Ico (0 : ℝ) 1).Finite := by
  have hsub : liftRep F ⁻¹' {z} ∩ Set.Ico (0 : ℝ) 1 ⊆
      Set.range D.p ∪ ⋃ k : Fin (D.K + 1),
        (liftRep F ⁻¹' {z} ∩ Set.Ioo (D.p k.castSucc) (D.p k.succ)) := by
    intro x ⟨hxF, hxIco⟩
    by_cases hxp : x ∈ Set.range D.p
    · exact Or.inl hxp
    · obtain ⟨k, hkx, _⟩ := D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico hxIco
      have hxIoo : x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ) :=
        ⟨lt_of_le_of_ne hkx.1 fun h ↦ hxp ⟨k.castSucc, h⟩, hkx.2⟩
      exact Or.inr (mem_iUnion.mpr ⟨k, hxF, hxIoo⟩)
  refine ((Set.finite_range D.p).union (Set.finite_iUnion fun k ↦
    Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_)).subset hsub
  have hrep (x : ℝ) (hx : x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ)) :
      liftRep F x = D.c k + D.M k * (x - D.p k.castSucc) := by
    have hm := D.hnoInt k ⟨x, hx, rfl⟩
    have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hm.1.le, hm.2⟩
    rw [liftRep_def, Int.fract, hfl, c_def, D.haff k x (Ioo_subset_Icc_self hx)]
    ring
  have heq : D.c k + D.M k * (x₁ - D.p k.castSucc) = D.c k + D.M k * (x₂ - D.p k.castSucc) := by
    rw [← hrep x₁ hx₁.2, ← hrep x₂ hx₂.2, hx₁.1, hx₂.1]
  linarith [mul_left_cancel₀ (D.hM_ne k) (add_left_cancel heq)]

/-- Lemma 13 `(i)`: `liftRep (hCompLift F)` preserves Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_liftRep_hCompLift_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
      volume (liftRep (hCompLift F) ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A := by
  let Grep : ℝ → ℝ := liftRep (hCompLift F)
  have hmeasG : Measurable Grep := measurable_liftRep D.continuous_hCompLift_of_data
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ : Measure ℝ := ν.map Grep
  have hfin_ν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply' measurableSet_Ico, Set.univ_inter, Real.volume_Ico]; simp⟩
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν Grep
  have hIic : ∀ y : ℝ, μ (Set.Iic y) = ν (Set.Iic y) := fun y ↦ by
    rw [Measure.map_apply hmeasG measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Ico, Measure.restrict_apply' measurableSet_Ico]
    rcases lt_or_ge y 0 with hy0 | hy0
    · have h1 : Grep ⁻¹' Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro _ _
        linarith [(liftRep_mem_Ico (hCompLift F) x).1]
      have h2 : Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_empty_iff_false, iff_false, not_and]
        intro _ _ _
        linarith
      rw [h1, h2]
    · rcases le_or_gt 1 y with hy1 | hy1
      · have h1 : Grep ⁻¹' Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
          inter_eq_right.mpr fun x _ ↦ (liftRep_mem_Ico (hCompLift F) x).2.le.trans hy1
        have h2 : Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
          inter_eq_right.mpr fun _ hx ↦ hx.2.le.trans hy1
        rw [h1, h2]
      · have hyIcc : y ∈ Set.Icc (outerHomeo F 0) (outerHomeo F 1) := by
          rw [outerHomeo_zero, outerHomeo_one]; exact ⟨hy0, hy1.le⟩
        obtain ⟨u, huIcc, hu⟩ :=
          intermediate_value_Icc zero_le_one D.continuous_outerHomeo_of_data.continuousOn hyIcc
        have hle_iff (x : ℝ) : Grep x ≤ y ↔ liftRep F x ≤ u := by
          rw [show Grep x = liftRep (hCompLift F) x from rfl,
            D.liftRep_hCompLift_eq_outerHomeo x, ← hu]
          exact D.strictMonoOn_outerHomeo_of_data.le_iff_le
            (Ico_subset_Icc_self (liftRep_mem_Ico F x)) huIcc
        have hpre : Grep ⁻¹' Set.Iic y ∩ Set.Ico (0 : ℝ) 1 =
            liftRep F ⁻¹' Set.Iic u ∩ Set.Ico (0 : ℝ) 1 := by
          ext x
          exact and_congr_left fun _ ↦ hle_iff x
        rw [hpre]
        have hnull0u :
            (liftRep F ⁻¹' Set.Iic u ∩ Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
              (liftRep F ⁻¹' Set.Ioo 0 u ∩ Set.Ico (0 : ℝ) 1 : Set ℝ) := by
          have hae : ∀ᵐ x ∂(volume : Measure ℝ),
              x ∉ (liftRep F ⁻¹' {0} ∩ Set.Ico (0 : ℝ) 1) ∪
                (liftRep F ⁻¹' {u} ∩ Set.Ico (0 : ℝ) 1) := by
            rw [ae_iff]
            simp only [not_not, ofPred_mem_eq]
            exact ((D.finite_preimage_liftRep_singleton 0).union
              (D.finite_preimage_liftRep_singleton u)).measure_zero volume
          filter_upwards [hae] with x hx
          simp only [mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff, not_or,
            not_and] at hx
          refine ⟨fun ⟨hxu, hxIco⟩ ↦ ⟨⟨?_, ?_⟩, hxIco⟩,
            fun ⟨hxu, hxIco⟩ ↦ ⟨hxu.2.le, hxIco⟩⟩
          · exact lt_of_le_of_ne (liftRep_mem_Ico F x).1 fun h0 ↦ hx.1 h0.symm hxIco
          · exact lt_of_le_of_ne hxu fun h1 ↦ hx.2 h1 hxIco
        rw [measure_congr hnull0u]
        have hrhs : volume (Set.Iic y ∩ Set.Ico (0 : ℝ) 1) = ENNReal.ofReal y := by
          have hinter : Set.Iic y ∩ Set.Ico (0 : ℝ) 1 = Set.Icc (0 : ℝ) y := by
            ext x
            simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hy1⟩⟩
          rw [hinter, Real.volume_Icc, sub_zero]
        rw [hrhs]
        rcases eq_or_lt_of_le huIcc.1 with rfl | hu0
        · rw [Set.Ioo_self, Set.preimage_empty, Set.empty_inter, measure_empty, ← hu,
            outerHomeo_zero, ENNReal.ofReal_zero]
        · have hu1 : u < 1 := lt_of_le_of_ne huIcc.2 fun h1 ↦ by
            rw [h1, outerHomeo_one] at hu; linarith
          rw [← hu, outerHomeo_of_mem_Ioo F hu0 hu1, ENNReal.ofReal_toReal]
          have hfin : volume (liftRep F ⁻¹' Set.Ioo 0 u ∩ Set.Ico (0 : ℝ) 1) ≤
              volume (Set.Ico (0 : ℝ) 1) := measure_mono inter_subset_right
          exact (lt_of_le_of_lt hfin (by rw [Real.volume_Ico]; simp)).ne
  have heq : μ = ν := Measure.ext_of_Iic μ ν hIic
  intro A hA hAsub
  have hμν := congrArg (· A) heq
  rw [Measure.map_apply hmeasG hA, Measure.restrict_apply' measurableSet_Ico,
    Measure.restrict_apply' measurableSet_Ico, inter_eq_left.mpr hAsub] at hμν
  exact hμν

end MeasureAndZeroPreimage

section WrapStructureAndPiecewiseAffine

/-- Constant floor `D.n 0` equals `⌊F 0⌋`. -/
theorem n_zero_eq_floor {F : ℝ → ℝ} (D : InTildeF0Data F) : D.n 0 = ⌊F 0⌋ := by
  have hlt1 : (⌊F 0⌋ : ℝ) < F 0 :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦
      D.hlr0_mem.1.1.ne (by rw [liftRep_def, ← heq, Int.fract_intCast])
  have hlt2 : F 0 < (⌊F 0⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hopen : IsOpen (F ⁻¹' Set.Ioo (⌊F 0⌋ : ℝ) ((⌊F 0⌋ : ℝ) + 1)) :=
    isOpen_Ioo.preimage D.hcont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hlt1, hlt2⟩
  have hp1 : (0 : ℝ) < D.p (0 : Fin (D.K + 1)).succ := by
    simpa [D.hp_sub.isIntervalSubdivision.apply_zero] using D.hp_sub.apply_castSucc_lt_succ 0
  let x : ℝ := min (r / 2) (D.p (0 : Fin (D.K + 1)).succ / 2)
  have hx_pos : 0 < x := lt_min (half_pos hr_pos) (half_pos hp1)
  have hx_Ioo : x ∈ Set.Ioo (D.p (0 : Fin (D.K + 1)).castSucc) (D.p (0 : Fin (D.K + 1)).succ) := by
    rw [Fin.castSucc_zero, D.hp_sub.isIntervalSubdivision.apply_zero]
    exact ⟨hx_pos, (min_le_right _ _).trans_lt (half_lt_self hp1)⟩
  have hx_ball : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have h1 := hr_sub hx_ball
  have h2 := D.hnoInt 0 ⟨x, hx_Ioo, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (D.n 0 : ℝ) + 1 ≤ (⌊F 0⌋ : ℝ) := by exact_mod_cast h
    linarith [h1.1, h2.2]
  · have : (⌊F 0⌋ : ℝ) + 1 ≤ (D.n 0 : ℝ) := by exact_mod_cast h
    linarith [h1.2, h2.1]

/-- Constant floor `D.n (Fin.last D.K)` equals `⌊F 1⌋`. -/
theorem n_last_eq_floor {F : ℝ → ℝ} (D : InTildeF0Data F) :
    D.n (Fin.last D.K) = ⌊F 1⌋ := by
  have hF1 : F 1 = F 0 + D.d := by simpa using D.hdeg 0
  have hlr1 : liftRep F 1 = liftRep F 0 := by
    rw [liftRep_def, liftRep_def, hF1, Int.fract_add_intCast]
  have hlt1 : (⌊F 1⌋ : ℝ) < F 1 :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦
      D.hlr0_mem.1.1.ne (by rw [← hlr1, liftRep_def, ← heq, Int.fract_intCast])
  have hlt2 : F 1 < (⌊F 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hopen : IsOpen (F ⁻¹' Set.Ioo (⌊F 1⌋ : ℝ) ((⌊F 1⌋ : ℝ) + 1)) :=
    isOpen_Ioo.preimage D.hcont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 1 ⟨hlt1, hlt2⟩
  have hpK : D.p (Fin.last D.K).castSucc < 1 := by
    simpa [D.hp_sub.isIntervalSubdivision.apply_last, Fin.succ_last] using
      D.hp_sub.apply_castSucc_lt_succ (Fin.last D.K)
  let δ : ℝ := min (r / 2) ((1 - D.p (Fin.last D.K).castSucc) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hpK))
  let x : ℝ := 1 - δ
  have hx_Ioo : x ∈ Set.Ioo (D.p (Fin.last D.K).castSucc) (D.p (Fin.last D.K).succ) := by
    rw [Fin.succ_last, D.hp_sub.isIntervalSubdivision.apply_last]
    exact ⟨by linarith [min_le_right (r / 2) ((1 - D.p (Fin.last D.K).castSucc) / 2)],
      by linarith⟩
  have hx_ball : x ∈ Metric.ball 1 r := by
    rw [Metric.mem_ball, Real.dist_eq, show x - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have h1 := hr_sub hx_ball
  have h2 := D.hnoInt (Fin.last D.K) ⟨x, hx_Ioo, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (D.n (Fin.last D.K) : ℝ) + 1 ≤ (⌊F 1⌋ : ℝ) := by exact_mod_cast h
    linarith [h1.1, h2.2]
  · have : (⌊F 1⌋ : ℝ) + 1 ≤ (D.n (Fin.last D.K) : ℝ) := by exact_mod_cast h
    linarith [h1.2, h2.1]

/-- Left fractional height on cell `0` equals `liftRep F 0`. -/
theorem c_zero_eq_liftRep_zero {F : ℝ → ℝ} (D : InTildeF0Data F) : D.c 0 = liftRep F 0 := by
  rw [D.c_def, Fin.castSucc_zero, D.hp_sub.isIntervalSubdivision.apply_zero,
    D.n_zero_eq_floor, liftRep_def, Int.fract]

/-- Right fractional height on the last cell equals `liftRep F 0`. -/
theorem dv_last_eq_liftRep_zero {F : ℝ → ℝ} (D : InTildeF0Data F) :
    D.dv (Fin.last D.K) = liftRep F 0 := by
  have hF1 : F 1 = F 0 + D.d := by simpa using D.hdeg 0
  rw [D.dv_def, Fin.succ_last, D.hp_sub.isIntervalSubdivision.apply_last, D.n_last_eq_floor,
    ← Int.fract, ← liftRep_def, liftRep_def, liftRep_def, hF1, Int.fract_add_intCast]

private lemma c_mem_S_or_one {F : ℝ → ℝ} (D : InTildeF0Data F) {k : Fin (D.K + 1)}
    (hk : k ≠ 0) : D.c k ∈ outerHomeoS F ∪ {1} := by
  have hIcc := (D.a_lt_b_and_mem_Icc k).2.2.2.1
  rcases eq_or_lt_of_le hIcc.2 with h1 | hlt1
  · exact Or.inr h1
  · left
    have hfl : ⌊F (D.p k.castSucc)⌋ = D.n k := by
      rw [D.c_def] at hIcc hlt1
      exact Int.floor_eq_iff.mpr ⟨by linarith [hIcc.1], by linarith⟩
    have hlr : D.c k = liftRep F (D.p k.castSucc) := by
      rw [liftRep_def, Int.fract, hfl, D.c_def]
    have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk
    let j : Fin D.K := ⟨k.val - 1, by omega⟩
    have hjk : D.p j.succ.castSucc = D.p k.castSucc :=
      congrArg D.p (Fin.ext (by simp [j]; omega))
    have hxnd : D.p k.castSucc ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := hjk ▸ D.hnode_nd j
    rw [D.hnd_S] at hxnd
    rw [hlr]
    exact hxnd.2

private lemma dv_mem_S_or_one {F : ℝ → ℝ} (D : InTildeF0Data F) {k : Fin (D.K + 1)}
    (hk : k ≠ Fin.last D.K) : D.dv k ∈ outerHomeoS F ∪ {1} := by
  have hIcc := (D.a_lt_b_and_mem_Icc k).2.2.2.2.1
  rcases eq_or_lt_of_le hIcc.2 with h1 | hlt1
  · exact Or.inr h1
  · left
    have hfl : ⌊F (D.p k.succ)⌋ = D.n k := by
      rw [D.dv_def] at hIcc hlt1
      exact Int.floor_eq_iff.mpr ⟨by linarith [hIcc.1], by linarith⟩
    have hlr : D.dv k = liftRep F (D.p k.succ) := by
      rw [liftRep_def, Int.fract, hfl, D.dv_def]
    have hklt : k.val < D.K := Fin.val_lt_last hk
    let j : Fin D.K := ⟨k.val, hklt⟩
    have hjk : D.p j.succ.castSucc = D.p k.succ := congrArg D.p (Fin.ext (by simp [j]))
    have hxnd : D.p k.succ ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := hjk ▸ D.hnode_nd j
    rw [D.hnd_S] at hxnd
    rw [hlr]
    exact hxnd.2

/-- Lower endpoint of the glued boundary interval around `liftRep F 0`. -/
noncomputable def Lwrap {F : ℝ → ℝ} (D : InTildeF0Data F) : ℝ :=
  if 0 < D.M 0 then D.a (Fin.last D.K) else D.a 0

/-- Upper endpoint of the glued boundary interval around `liftRep F 0`. -/
noncomputable def Uwrap {F : ℝ → ℝ} (D : InTildeF0Data F) : ℝ :=
  if 0 < D.M 0 then D.b 0 else D.b (Fin.last D.K)

/-- Ordering and endpoint characterization of the glued wrap interval `[Lwrap D, Uwrap D]`. -/
theorem a_b_wrap_order {F : ℝ → ℝ} (D : InTildeF0Data F) :
    0 ≤ Lwrap D ∧ Lwrap D < liftRep F 0 ∧ liftRep F 0 < Uwrap D ∧ Uwrap D ≤ 1 ∧
      Lwrap D ∈ outerHomeoS F ∧ Uwrap D ∈ outerHomeoS F ∪ {1} ∧
      ((0 < D.M 0 ∧ D.a (Fin.last D.K) = Lwrap D ∧ D.b (Fin.last D.K) = liftRep F 0 ∧
          D.a 0 = liftRep F 0 ∧ D.b 0 = Uwrap D) ∨
       (D.M 0 < 0 ∧ D.a 0 = Lwrap D ∧ D.b 0 = liftRep F 0 ∧
          D.a (Fin.last D.K) = liftRep F 0 ∧ D.b (Fin.last D.K) = Uwrap D)) := by
  have h2K := D.two_le_K
  have h0ne : (0 : Fin (D.K + 1)) ≠ Fin.last D.K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hstep (k : Fin (D.K + 1)) :
      D.dv k = D.c k + D.M k * (D.p k.succ - D.p k.castSucc) := by
    rw [D.dv_def, D.c_def, D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
    ring
  have hlen (k : Fin (D.K + 1)) : 0 < D.p k.succ - D.p k.castSucc :=
    sub_pos.mpr (D.hp_sub.apply_castSucc_lt_succ k)
  rcases lt_or_gt_of_ne (D.hM_ne 0) with hneg | hpos
  · have hM_last : D.M (Fin.last D.K) < 0 := D.hM_wrap ▸ hneg
    have hlt0 : D.dv 0 < D.c 0 := by nlinarith [hstep 0, hlen 0]
    have hltK : D.dv (Fin.last D.K) < D.c (Fin.last D.K) := by
      nlinarith [hstep (Fin.last D.K), hlen (Fin.last D.K)]
    have ha0 : D.a 0 = D.dv 0 := D.a_def 0 ▸ min_eq_right hlt0.le
    have hb0 : D.b 0 = D.c 0 := D.b_def 0 ▸ max_eq_left hlt0.le
    have haK : D.a (Fin.last D.K) = D.dv (Fin.last D.K) :=
      D.a_def (Fin.last D.K) ▸ min_eq_right hltK.le
    have hbK : D.b (Fin.last D.K) = D.c (Fin.last D.K) :=
      D.b_def (Fin.last D.K) ▸ max_eq_left hltK.le
    have hL : Lwrap D = D.a 0 := by dsimp only [Lwrap]; simp [hneg.not_gt]
    have hU : Uwrap D = D.b (Fin.last D.K) := by dsimp only [Uwrap]; simp [hneg.not_gt]
    have h0L : 0 ≤ Lwrap D := hL ▸ (D.a_lt_b_and_mem_Icc 0).1
    have hLlt : Lwrap D < liftRep F 0 := by
      rw [hL, ha0, ← D.c_zero_eq_liftRep_zero]; exact hlt0
    have hUlt : liftRep F 0 < Uwrap D := by
      rw [hU, hbK, ← D.dv_last_eq_liftRep_zero]; exact hltK
    have hU1 : Uwrap D ≤ 1 := hU ▸ (D.a_lt_b_and_mem_Icc (Fin.last D.K)).2.2.1
    have hLS : Lwrap D ∈ outerHomeoS F := by
      have hm := hL ▸ ha0 ▸ D.dv_mem_S_or_one h0ne
      rcases hm with h | h
      · exact h
      · exfalso; linarith [h ▸ hLlt, D.hlr0_mem.1.2]
    have hUS : Uwrap D ∈ outerHomeoS F ∪ {1} := hU ▸ hbK ▸ D.c_mem_S_or_one h0ne.symm
    exact ⟨h0L, hLlt, hUlt, hU1, hLS, hUS,
      Or.inr ⟨hneg, hL.symm, hb0.trans D.c_zero_eq_liftRep_zero,
        haK.trans D.dv_last_eq_liftRep_zero, hU.symm⟩⟩
  · have hM_last : 0 < D.M (Fin.last D.K) := D.hM_wrap ▸ hpos
    have hlt0 : D.c 0 < D.dv 0 := by nlinarith [hstep 0, hlen 0]
    have hltK : D.c (Fin.last D.K) < D.dv (Fin.last D.K) := by
      nlinarith [hstep (Fin.last D.K), hlen (Fin.last D.K)]
    have ha0 : D.a 0 = D.c 0 := D.a_def 0 ▸ min_eq_left hlt0.le
    have hb0 : D.b 0 = D.dv 0 := D.b_def 0 ▸ max_eq_right hlt0.le
    have haK : D.a (Fin.last D.K) = D.c (Fin.last D.K) :=
      D.a_def (Fin.last D.K) ▸ min_eq_left hltK.le
    have hbK : D.b (Fin.last D.K) = D.dv (Fin.last D.K) :=
      D.b_def (Fin.last D.K) ▸ max_eq_right hltK.le
    have hL : Lwrap D = D.a (Fin.last D.K) := by dsimp only [Lwrap]; simp [hpos]
    have hU : Uwrap D = D.b 0 := by dsimp only [Uwrap]; simp [hpos]
    have h0L : 0 ≤ Lwrap D := hL ▸ (D.a_lt_b_and_mem_Icc (Fin.last D.K)).1
    have hLlt : Lwrap D < liftRep F 0 := by
      rw [hL, haK, ← D.dv_last_eq_liftRep_zero]; exact hltK
    have hUlt : liftRep F 0 < Uwrap D := by
      rw [hU, hb0, ← D.c_zero_eq_liftRep_zero]; exact hlt0
    have hU1 : Uwrap D ≤ 1 := hU ▸ (D.a_lt_b_and_mem_Icc 0).2.2.1
    have hLS : Lwrap D ∈ outerHomeoS F := by
      have hm := hL ▸ haK ▸ D.c_mem_S_or_one h0ne.symm
      rcases hm with h | h
      · exact h
      · exfalso; linarith [h ▸ hLlt, D.hlr0_mem.1.2]
    have hUS : Uwrap D ∈ outerHomeoS F ∪ {1} := hU ▸ hb0 ▸ D.dv_mem_S_or_one h0ne
    exact ⟨h0L, hLlt, hUlt, hU1, hLS, hUS,
      Or.inl ⟨hpos, hL.symm, hbK.trans D.dv_last_eq_liftRep_zero,
        ha0.trans D.c_zero_eq_liftRep_zero, hU.symm⟩⟩

private lemma max_min_add_max_min {L M U y : ℝ} (hLM : L ≤ M) (hMU : M ≤ U) :
    max 0 (min y M - L) + max 0 (min y U - M) = max 0 (min y U - L) := by
  rcases le_total y L with h1 | h1
  · have h2 : min y M - L ≤ 0 := by linarith [min_le_left y M]
    have h3 : min y U - M ≤ 0 := by linarith [min_le_left y U]
    have h4 : min y U - L ≤ 0 := by linarith [min_le_left y U]
    rw [max_eq_left h2, max_eq_left h3, max_eq_left h4, add_zero]
  · rcases le_total y M with h2 | h2
    · rw [min_eq_left h2, min_eq_left (h2.trans hMU), max_eq_right (sub_nonneg.mpr h1),
        max_eq_left (sub_nonpos.mpr h2), add_zero]
    · rcases le_total y U with h3 | h3
      · rw [min_eq_right h2, min_eq_left h3, max_eq_right (sub_nonneg.mpr hLM),
          max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr (hLM.trans h2))]
        ring
      · rw [min_eq_right (hMU.trans h3), min_eq_right h3,
          max_eq_right (sub_nonneg.mpr hLM), max_eq_right (sub_nonneg.mpr hMU),
          max_eq_right (sub_nonneg.mpr (hLM.trans hMU))]
        ring

/-- Interior cell indices strictly between `0` and `Fin.last D.K`. -/
noncomputable def interiorCells {F : ℝ → ℝ} (D : InTildeF0Data F) :
    Finset (Fin (D.K + 1)) :=
  Finset.univ.filter fun k : Fin (D.K + 1) ↦ k ≠ 0 ∧ k ≠ Fin.last D.K

private lemma outerHomeo_wrap_formula {F : ℝ → ℝ} (D : InTildeF0Data F) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    outerHomeo F y =
      |D.M 0|⁻¹ * max 0 (min y (Uwrap D) - Lwrap D) +
        ∑ k ∈ interiorCells D, |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k) := by
  rw [D.outerHomeo_formula_on_Icc hy]
  have h2K := D.two_le_K
  have h0ne : (0 : Fin (D.K + 1)) ≠ Fin.last D.K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let f : Fin (D.K + 1) → ℝ := fun k ↦ |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k)
  have hsplit : (∑ k : Fin (D.K + 1), f k) =
      (f 0 + f (Fin.last D.K)) + ∑ k ∈ interiorCells D, f k := by
    have hunion : (Finset.univ : Finset (Fin (D.K + 1))) =
        insert 0 (insert (Fin.last D.K) (interiorCells D)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, interiorCells, Finset.mem_filter, true_and,
        true_iff]
      tauto
    have h0not : (0 : Fin (D.K + 1)) ∉ insert (Fin.last D.K) (interiorCells D) := by
      simp [h0ne, interiorCells]
    have hKnot : Fin.last D.K ∉ interiorCells D := by simp [interiorCells]
    rw [hunion, Finset.sum_insert h0not, Finset.sum_insert hKnot, add_assoc]
  rw [hsplit]
  congr 1
  have ho := D.a_b_wrap_order
  dsimp only [f]
  rcases ho.2.2.2.2.2.2 with ⟨_, hKa, hKb, h0a, h0b⟩ | ⟨_, h0a, h0b, hKa, hKb⟩
  · rw [← D.hM_wrap, hKa, hKb, h0a, h0b, ← mul_add,
      add_comm (max 0 (min y (Uwrap D) - liftRep F 0)),
      max_min_add_max_min ho.2.1.le ho.2.2.1.le]
  · rw [← D.hM_wrap, h0a, h0b, hKa, hKb, ← mul_add,
      max_min_add_max_min ho.2.1.le ho.2.2.1.le]

private lemma affineOn_max_min_of_no_mem_Ioo {a b U V : ℝ} (hUV : U < V)
    (hU : U ∉ Set.Ioo a b) (hV : V ∉ Set.Ioo a b) :
    ∃ c s : ℝ, (s = 0 ∨ s = 1) ∧ ∀ y ∈ Set.Icc a b, max 0 (min y V - U) = c + s * (y - a) := by
  have hV_cases : V ≤ a ∨ b ≤ V := not_and_or.mp hV |>.imp not_lt.mp not_lt.mp
  have hU_cases : U ≤ a ∨ b ≤ U := not_and_or.mp hU |>.imp not_lt.mp not_lt.mp
  rcases hV_cases with hVa | hbV
  · refine ⟨V - U, 0, Or.inl rfl, fun y hy ↦ ?_⟩
    rw [min_eq_right (hVa.trans hy.1), max_eq_right (sub_nonneg.mpr hUV.le), zero_mul, add_zero]
  · rcases hU_cases with hUa | hbU
    · refine ⟨a - U, 1, Or.inr rfl, fun y hy ↦ ?_⟩
      rw [min_eq_left (hy.2.trans hbV), max_eq_right (sub_nonneg.mpr (hUa.trans hy.1)), one_mul]
      ring
    · refine ⟨0, 0, Or.inl rfl, fun y hy ↦ ?_⟩
      rw [min_eq_left (hy.2.trans hbV), max_eq_left (sub_nonpos.mpr (hy.2.trans hbU)), zero_mul,
        add_zero]

/-- On any open subinterval `(u, v) ⊆ [0, 1]` where a piecewise affine lift `G` is differentiable,
`G` is affine with nonzero slope across `[u, v]`. -/
theorem affine_on_interval_of_pa_local {G : ℝ → ℝ} (hGcont : Continuous G)
    {N : ℕ} {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ), G x = G (s k.castSucc) + m k * (x - s k.castSucc))
    {u v : ℝ} (h0u : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hdiff_open : ∀ x ∈ Set.Ioo u v, DifferentiableAt ℝ G x) :
    ∃ M : ℝ, M ≠ 0 ∧ ∀ x ∈ Set.Icc u v, G x = G u + M * (x - u) := by
  have hxmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hxmid01 : (u + v) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k₀, hk₀, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico hxmid01
  let M : ℝ := deriv G ((u + v) / 2)
  have hM_ne : M ≠ 0 := by
    by_cases heq : (u + v) / 2 = s k₀.castSucc
    · have hk₀_pos : 0 < k₀.val := Fin.pos_of_ne_zero fun h0 ↦ by
        have hzero : (u + v) / 2 = 0 := by
          rw [heq, h0, Fin.castSucc_zero, hs.isIntervalSubdivision.apply_zero]
        linarith
      let p : Fin (N + 1) := ⟨k₀.val - 1, by omega⟩
      have hps : p.succ = k₀.castSucc := Fin.ext (by simp [p]; omega)
      have hd := deriv_at_subdivision_node_local (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k₀) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k₀).2 t ht) (heq ▸ hdiff_open _ hxmid)
      rw [show M = deriv G (s k₀.castSucc) by simp only [M, heq], ← hd.2]
      exact (haff k₀).1
    · have hd := differentiableAt_and_deriv_of_affine_Ioo
        ⟨lt_of_le_of_ne hk₀.1 (Ne.symm heq), hk₀.2⟩
        (fun t ht ↦ (haff k₀).2 t (Ioo_subset_Icc_self ht))
      rw [show M = deriv G ((u + v) / 2) from rfl, hd.2]
      exact (haff k₀).1
  have hloc : IsLocallyConstant (fun x : Set.Ioo u v ↦ deriv G x.1) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hx01 : x.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    obtain ⟨k, hkx, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico hx01
    by_cases hxk : x.1 = s k.castSucc
    · have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦ by
        have hzero : x.1 = 0 := by
          rw [hxk, h0, Fin.castSucc_zero, hs.isIntervalSubdivision.apply_zero]
        linarith [x.2.1]
      let p : Fin (N + 1) := ⟨k.val - 1, by omega⟩
      have hps : p.succ = k.castSucc := Fin.ext (by simp [p]; omega)
      have hd := deriv_at_subdivision_node_local (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k).2 t ht) (hxk ▸ hdiff_open x.1 x.2)
      refine ⟨Subtype.val ⁻¹' Set.Ioo (s p.castSucc) (s k.succ),
        isOpen_Ioo.preimage continuous_subtype_val, ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
      · rw [hxk, ← hps]; exact hs.apply_castSucc_lt_succ p
      · rw [hxk]; exact hs.apply_castSucc_lt_succ k
      · rcases lt_trichotomy y.1 (s k.castSucc) with hlt | heq | hgt
        · have hyIoo : y.1 ∈ Set.Ioo (s p.castSucc) (s p.succ) := ⟨hy.1, hps ▸ hlt⟩
          have hdy := (differentiableAt_and_deriv_of_affine_Ioo hyIoo
            (fun t ht ↦ (haff p).2 t (Ioo_subset_Icc_self ht))).2
          rw [hdy, hd.1, ← hxk]
        · rw [heq, ← hxk]
        · have hyIoo : y.1 ∈ Set.Ioo (s k.castSucc) (s k.succ) := ⟨hgt, hy.2⟩
          have hdy := (differentiableAt_and_deriv_of_affine_Ioo hyIoo
            (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
          rw [hdy, hd.2, ← hxk]
    · have hxIoo : x.1 ∈ Set.Ioo (s k.castSucc) (s k.succ) :=
        ⟨lt_of_le_of_ne hkx.1 (Ne.symm hxk), hkx.2⟩
      have hdx := (differentiableAt_and_deriv_of_affine_Ioo hxIoo
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
      refine ⟨Subtype.val ⁻¹' Set.Ioo (s k.castSucc) (s k.succ),
        isOpen_Ioo.preimage continuous_subtype_val, hxIoo, fun y hy ↦ ?_⟩
      have hdy := (differentiableAt_and_deriv_of_affine_Ioo hy
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
      rw [hdy, hdx]
  have hderiv_const : ∀ x ∈ Set.Ioo u v, deriv G x = M := fun x hx ↦
    have : PreconnectedSpace (Set.Ioo u v) := Subtype.preconnectedSpace isPreconnected_Ioo
    hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨(u + v) / 2, hxmid⟩
  let g : ℝ → ℝ := fun x ↦ G ((u + v) / 2) + M * (x - (u + v) / 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo u v) := fun x _ ↦
    ((hasDerivAt_affine_local (G ((u + v) / 2)) M ((u + v) / 2) x).differentiableAt
      ).differentiableWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo u v, deriv g x = M := fun x _ ↦
    (hasDerivAt_affine_local (G ((u + v) / 2)) M ((u + v) / 2) x).deriv
  have heq_Ioo : Set.EqOn G g (Set.Ioo u v) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx ↦ (hdiff_open x hx).differentiableWithinAt) hg_diff
    (fun x hx ↦ (hderiv_const x hx).trans (hg_deriv x hx).symm) hxmid (by simp [g])
  have heq_Icc : Set.EqOn G g (Set.Icc u v) := by
    have hsub : Set.Ioo u v ⊆ {x : ℝ | G x = g x} := heq_Ioo
    have hcl := (isClosed_eq hGcont hg_cont).closure_subset_iff.mpr hsub
    rw [closure_Ioo huv.ne] at hcl
    exact hcl
  have hGu : G u = G ((u + v) / 2) + M * (u - (u + v) / 2) := heq_Icc ⟨le_rfl, huv.le⟩
  refine ⟨M, hM_ne, fun x hx ↦ ?_⟩
  rw [heq_Icc hx, hGu]
  dsimp only [g]
  ring

private lemma hCompLift_eq_on_cell {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    ∀ x ∈ Set.Icc (D.p k.castSucc) (D.p k.succ),
      hCompLift F x = outerHomeo F (F x - D.n k) + D.n k := by
  have hsub : Set.Ioo (D.p k.castSucc) (D.p k.succ) ⊆
      {x : ℝ | hCompLift F x = outerHomeo F (F x - D.n k) + D.n k} := by
    intro x hx
    have hm := D.hnoInt k ⟨x, hx, rfl⟩
    have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hm.1.le, hm.2⟩
    dsimp only [mem_ofPred_eq]
    rw [hCompLift_eq, liftRep_def, Int.fract, hfl]
  have hcontR : Continuous (fun x : ℝ ↦ outerHomeo F (F x - D.n k) + D.n k) :=
    (D.continuous_outerHomeo_of_data.comp (D.hcont.sub continuous_const)).add continuous_const
  have hcl := (isClosed_eq D.continuous_hCompLift_of_data hcontR).closure_subset_iff.mpr hsub
  rw [closure_Ioo (D.hp_sub.apply_castSucc_lt_succ k).ne] at hcl
  exact hcl

private noncomputable def bFin {F : ℝ → ℝ} (D : InTildeF0Data F) : Finset ℝ :=
  {0, 1, Lwrap D, Uwrap D} ∪ ((interiorCells D).image D.a) ∪ ((interiorCells D).image D.b)

private lemma bFin_props {F : ℝ → ℝ} (D : InTildeF0Data F) :
    (0 : ℝ) ∈ bFin D ∧ (1 : ℝ) ∈ bFin D ∧
      (∀ z ∈ bFin D, z ∈ outerHomeoS F ∪ {1}) ∧
      (∀ z ∈ bFin D, z ∈ Set.Icc (0 : ℝ) 1) := by
  have ho := D.a_b_wrap_order
  have h0S : (0 : ℝ) ∈ outerHomeoS F := Or.inl rfl
  refine ⟨by simp [bFin], by simp [bFin], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [bFin, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hz
    rcases hz with (((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl h0S
    · exact Or.inr rfl
    · exact Or.inl ho.2.2.2.2.1
    · exact ho.2.2.2.2.2.1
    · have hk' := Finset.mem_filter.mp hk
      rcases D.a_def k ▸ min_cases (D.c k) (D.dv k) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h ▸ D.c_mem_S_or_one hk'.2.1
      · exact h ▸ D.dv_mem_S_or_one hk'.2.2
    · have hk' := Finset.mem_filter.mp hk
      rcases D.b_def k ▸ max_cases (D.c k) (D.dv k) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h ▸ D.c_mem_S_or_one hk'.2.1
      · exact h ▸ D.dv_mem_S_or_one hk'.2.2
  · simp only [bFin, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hz
    rcases hz with (((rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨ho.1, ho.2.1.le.trans D.hlr0_mem.1.2.le⟩
    · exact ⟨D.hlr0_mem.1.1.le.trans ho.2.2.1.le, ho.2.2.2.1⟩
    · exact ⟨(D.a_lt_b_and_mem_Icc k).1,
        (D.a_lt_b_and_mem_Icc k).2.1.le.trans (D.a_lt_b_and_mem_Icc k).2.2.1⟩
    · exact ⟨(D.a_lt_b_and_mem_Icc k).1.trans (D.a_lt_b_and_mem_Icc k).2.1.le,
        (D.a_lt_b_and_mem_Icc k).2.2.1⟩

private structure OuterHomeoSubdivData (F : ℝ → ℝ) (D : InTildeF0Data F) where
  Mh : ℕ
  q : Fin (Mh + 2) → ℝ
  hq_sub : Order.IsStrictIntervalSubdivision q 0 1
  hq_range : Set.range q = (bFin D : Set ℝ)
  m : Fin (Mh + 1) → ℝ
  hm_pos : ∀ i : Fin (Mh + 1), 0 < m i
  haff : ∀ i : Fin (Mh + 1), ∀ y ∈ Set.Icc (q i.castSucc) (q i.succ),
    outerHomeo F y = outerHomeo F (q i.castSucc) + m i * (y - q i.castSucc)

private noncomputable def extractOuterHomeoSubdiv {F : ℝ → ℝ} (D : InTildeF0Data F) :
    OuterHomeoSubdivData F D := by
  classical
  have hbp := bFin_props D
  have hcard2 : 2 ≤ (bFin D).card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ bFin D := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> [exact hbp.1; exact hbp.2.1]
    have hcard_p : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact hcard_p ▸ Finset.card_le_card hsub
  let Mh : ℕ := (bFin D).card - 2
  have hcard : (bFin D).card = Mh + 2 := by omega
  let q : Fin (Mh + 2) → ℝ := (bFin D).orderEmbOfFin hcard
  have hq0 : q 0 = 0 := by
    have hz : q ⟨0, by omega⟩ = (bFin D).min' ⟨0, hbp.1⟩ :=
      Finset.orderEmbOfFin_zero hcard (by omega)
    exact hz.trans (le_antisymm ((bFin D).min'_le 0 hbp.1)
      ((bFin D).le_min' ⟨0, hbp.1⟩ 0 fun z hz ↦ (hbp.2.2.2 z hz).1))
  have hql : q (Fin.last (Mh + 1)) = 1 := by
    have hl : q ⟨Mh + 1, by omega⟩ = (bFin D).max' ⟨1, hbp.2.1⟩ :=
      Finset.orderEmbOfFin_last hcard (by omega)
    exact hl.trans (le_antisymm ((bFin D).max'_le ⟨1, hbp.2.1⟩ 1 fun z hz ↦ (hbp.2.2.2 z hz).2)
      ((bFin D).le_max' 1 hbp.2.1))
  have hq_sub : Order.IsStrictIntervalSubdivision q 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨(bFin D).orderEmbOfFin hcard |>.strictMono, hq0, hql⟩
  have hq_range : Set.range q = (bFin D : Set ℝ) := Finset.range_orderEmbOfFin (bFin D) hcard
  have hnot_Ioo (i : Fin (Mh + 1)) {z : ℝ} (hz : z ∈ bFin D) :
      z ∉ Set.Ioo (q i.castSucc) (q i.succ) := fun hzIoo ↦ by
    obtain ⟨j, hj⟩ := hq_range.symm.subset (Finset.mem_coe.mpr hz)
    have h1 := hq_sub.strictMono.lt_iff_lt.mp (hj ▸ hzIoo.1)
    have h2 := hq_sub.strictMono.lt_iff_lt.mp (hj ▸ hzIoo.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have ho := D.a_b_wrap_order
  have hcell (i : Fin (Mh + 1)) : ∃ mi > 0, ∀ y ∈ Set.Icc (q i.castSucc) (q i.succ),
      outerHomeo F y = outerHomeo F (q i.castSucc) + mi * (y - q i.castSucc) := by
    have hL_mem : Lwrap D ∈ bFin D := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    have hU_mem : Uwrap D ∈ bFin D := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    have hw_aff : ∃ cw sw : ℝ, (sw = 0 ∨ sw = 1) ∧
        ∀ y ∈ Set.Icc (q i.castSucc) (q i.succ),
          max 0 (min y (Uwrap D) - Lwrap D) = cw + sw * (y - q i.castSucc) :=
      affineOn_max_min_of_no_mem_Ioo (ho.2.1.trans ho.2.2.1)
        (hnot_Ioo i hL_mem) (hnot_Ioo i hU_mem)
    have hk_aff (k : Fin (D.K + 1)) (hk : k ∈ interiorCells D) :
        ∃ ck sk : ℝ, (sk = 0 ∨ sk = 1) ∧ ∀ y ∈ Set.Icc (q i.castSucc) (q i.succ),
          max 0 (min y (D.b k) - D.a k) = ck + sk * (y - q i.castSucc) :=
      affineOn_max_min_of_no_mem_Ioo (D.a_lt_b_and_mem_Icc k).2.1
        (hnot_Ioo i (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hk))))
        (hnot_Ioo i (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
    choose! cw sw _ hcw using hw_aff
    choose! ck sk _ hck using hk_aff
    let C : ℝ := |D.M 0|⁻¹ * cw + ∑ k ∈ interiorCells D, |D.M k|⁻¹ * ck k
    let S : ℝ := |D.M 0|⁻¹ * sw + ∑ k ∈ interiorCells D, |D.M k|⁻¹ * sk k
    have hformula : ∀ y ∈ Set.Icc (q i.castSucc) (q i.succ),
        outerHomeo F y = C + S * (y - q i.castSucc) := fun y hy ↦ by
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hq_sub.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hy.1,
         hy.2.trans (hq_sub.isIntervalSubdivision.mem_Icc i.succ).2⟩
      rw [D.outerHomeo_wrap_formula hy01, hcw y hy]
      have hsum : (∑ k ∈ interiorCells D, |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k)) =
          ∑ k ∈ interiorCells D, (|D.M k|⁻¹ * ck k + (|D.M k|⁻¹ * sk k) * (y - q i.castSucc)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hck k hk y hy]; ring
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [C, S]; ring
    have hq_left := hformula (q i.castSucc) ⟨le_rfl, (hq_sub.apply_castSucc_lt_succ i).le⟩
    have hq_right := hformula (q i.succ) ⟨(hq_sub.apply_castSucc_lt_succ i).le, le_rfl⟩
    rw [sub_self, mul_zero, add_zero] at hq_left
    have hSpos : 0 < S := by
      have hlt := D.strictMonoOn_outerHomeo_of_data
        (hq_sub.isIntervalSubdivision.mem_Icc i.castSucc)
        (hq_sub.isIntervalSubdivision.mem_Icc i.succ) (hq_sub.apply_castSucc_lt_succ i)
      rw [hq_left, hq_right] at hlt
      exact (mul_pos_iff_of_pos_right
        (sub_pos.mpr (hq_sub.apply_castSucc_lt_succ i))).mp (by linarith)
    exact ⟨S, hSpos, fun y hy ↦ hq_left ▸ hformula y hy⟩
  choose! m hm_pos haff using hcell
  exact ⟨Mh, q, hq_sub, hq_range, m, hm_pos, haff⟩

/-- `outerHomeo F` is differentiable at every point of `(0, 1) \ outerHomeoS F`. -/
theorem differentiableAt_outerHomeo_of_not_mem_S {F : ℝ → ℝ} (D : InTildeF0Data F)
    {y : ℝ} (hy01 : y ∈ Set.Ioo (0 : ℝ) 1) (hyS : y ∉ outerHomeoS F) :
    DifferentiableAt ℝ (outerHomeo F) y := by
  let sd := extractOuterHomeoSubdiv D
  obtain ⟨i, hi, _⟩ :=
    sd.hq_sub.isIntervalSubdivision.existsUnique_mem_Ico (Ioo_subset_Ico_self hy01)
  have hy_not_q : y ≠ sd.q i.castSucc := fun heq ↦ by
    have hmem : y ∈ bFin D := Finset.mem_coe.mp (sd.hq_range ▸ heq ▸ Set.mem_range_self _)
    rcases (bFin_props D).2.2.1 y hmem with hS | rfl
    · exact hyS hS
    · exact hy01.2.ne rfl
  exact (differentiableAt_and_deriv_of_affine_Ioo ⟨lt_of_le_of_ne hi.1 hy_not_q.symm, hi.2⟩
    fun t ht ↦ sd.haff i t (Ioo_subset_Icc_self ht)).1

private lemma mem_uIoo_iff {a b x : ℝ} :
    x ∈ Set.uIoo a b ↔ (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ absurd (hab.trans h1 |>.trans h2) (lt_irrefl _)⟩
  · rw [Set.uIoo_self]
    exact ⟨fun h ↦ absurd h (Set.notMem_empty _),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) (lt_irrefl _))
        (fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) (lt_irrefl _))⟩
  · rw [Set.uIoo_of_gt hba]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd (hba.trans h1 |>.trans h2) (lt_irrefl _))
      id⟩

/-- Lemma 13 `(iii)`: `hCompLift F` is piecewise affine with nonzero slopes and continuous,
with `hCompLift F 1 = hCompLift F 0 + d`. -/
theorem isPiecewiseAffineLift_hCompLift_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    IsPiecewiseAffineLift (hCompLift F) := by
  classical
  let sd := extractOuterHomeoSubdiv D
  let Pre_fin : Finset ℝ :=
    (Finset.univ.image D.p) ∪
      ((Finset.univ ×ˢ bFin D).image fun (ky : Fin (D.K + 1) × ℝ) ↦
        Set.projIcc (D.p ky.1.castSucc) (D.p ky.1.succ)
          (D.hp_sub.apply_castSucc_lt_succ ky.1).le
          (D.p ky.1.castSucc + (ky.2 - D.c ky.1) / D.M ky.1))
  have h0Pre : (0 : ℝ) ∈ Pre_fin :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0,
      D.hp_sub.isIntervalSubdivision.apply_zero⟩)
  have h1Pre : (1 : ℝ) ∈ Pre_fin :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last (D.K + 1), Finset.mem_univ _,
      D.hp_sub.isIntervalSubdivision.apply_last⟩)
  have hPre_Icc : ∀ x ∈ Pre_fin, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
      exact D.hp_sub.isIntervalSubdivision.mem_Icc j
    · obtain ⟨⟨k, y⟩, _, rfl⟩ := Finset.mem_image.mp hx2
      have hp := (Set.projIcc (D.p k.castSucc) (D.p k.succ)
        (D.hp_sub.apply_castSucc_lt_succ k).le (D.p k.castSucc + (y - D.c k) / D.M k)).2
      exact ⟨(D.hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hp.1,
        hp.2.trans (D.hp_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
  have hcard2 : 2 ≤ Pre_fin.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ Pre_fin := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair (by norm_num) : ({0, 1} : Finset ℝ).card = 2) ▸
      Finset.card_le_card hsub
  let N : ℕ := Pre_fin.card - 2
  have hcard : Pre_fin.card = N + 2 := by omega
  let s : Fin (N + 2) → ℝ := Pre_fin.orderEmbOfFin hcard
  have hs0 : s 0 = 0 :=
    (Finset.orderEmbOfFin_zero hcard (by omega)).trans (le_antisymm (Pre_fin.min'_le 0 h0Pre)
      (Pre_fin.le_min' ⟨0, h0Pre⟩ 0 fun z hz ↦ (hPre_Icc z hz).1))
  have hsl : s (Fin.last (N + 1)) = 1 :=
    (Finset.orderEmbOfFin_last hcard (by omega)).trans
      (le_antisymm (Pre_fin.max'_le ⟨1, h1Pre⟩ 1 fun z hz ↦ (hPre_Icc z hz).2)
        (Pre_fin.le_max' 1 h1Pre))
  have hs_sub : Order.IsStrictIntervalSubdivision s 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨(Pre_fin.orderEmbOfFin hcard).strictMono, hs0, hsl⟩
  have hs_range : Set.range s = (Pre_fin : Set ℝ) := Finset.range_orderEmbOfFin Pre_fin hcard
  have hnot_Ioo (r : Fin (N + 1)) {x : ℝ} (hx : x ∈ Pre_fin) :
      x ∉ Set.Ioo (s r.castSucc) (s r.succ) := fun hxIoo ↦ by
    obtain ⟨j, hj⟩ := hs_range.symm.subset (Finset.mem_coe.mpr hx)
    have h1 := hs_sub.strictMono.lt_iff_lt.mp (hj ▸ hxIoo.1)
    have h2 := hs_sub.strictMono.lt_iff_lt.mp (hj ▸ hxIoo.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have hpiece : ∀ r : Fin (N + 1), ∃ mr : ℝ, mr ≠ 0 ∧
      ∀ x ∈ Set.Icc (s r.castSucc) (s r.succ),
        hCompLift F x = hCompLift F (s r.castSucc) + mr * (x - s r.castSucc) := by
    intro r
    let xm : ℝ := (s r.castSucc + s r.succ) / 2
    have hxm : xm ∈ Set.Ioo (s r.castSucc) (s r.succ) :=
      ⟨by dsimp [xm]; linarith [hs_sub.apply_castSucc_lt_succ r],
       by dsimp [xm]; linarith [hs_sub.apply_castSucc_lt_succ r]⟩
    obtain ⟨k, hk_xm, _⟩ := D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico
      ⟨(hs_sub.isIntervalSubdivision.mem_Icc r.castSucc).1.trans hxm.1.le,
       hxm.2.trans_le (hs_sub.isIntervalSubdivision.mem_Icc r.succ).2⟩
    have hsub_k : Set.Icc (s r.castSucc) (s r.succ) ⊆ Set.Icc (D.p k.castSucc) (D.p k.succ) := by
      have hp_not0 := hnot_Ioo r
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k.castSucc)))
      have hp_not1 := hnot_Ioo r
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k.succ)))
      have hlo : D.p k.castSucc ≤ s r.castSucc := by
        by_contra! hlt
        exact hp_not0 ⟨hlt, hk_xm.1.trans_lt hxm.2⟩
      have hhi : s r.succ ≤ D.p k.succ := by
        by_contra! hlt
        exact hp_not1 ⟨lt_trans hxm.1 hk_xm.2, hlt⟩
      exact Set.Icc_subset_Icc hlo hhi
    let φ : ℝ → ℝ := fun x ↦ F x - D.n k
    have hφ_aff : ∀ x ∈ Set.Icc (D.p k.castSucc) (D.p k.succ),
        φ x = D.c k + D.M k * (x - D.p k.castSucc) := fun x hx ↦ by
      dsimp only [φ]; rw [D.haff k x hx, D.c_def]; ring
    have hstep_k : D.dv k = D.c k + D.M k * (D.p k.succ - D.p k.castSucc) := by
      rw [D.dv_def, D.c_def,
        D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
      ring
    let ym : ℝ := φ xm
    have hxm_k : xm ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ) :=
      ⟨lt_of_le_of_ne hk_xm.1 fun h ↦ hnot_Ioo r
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k.castSucc)))
        (h ▸ hxm), hk_xm.2⟩
    have hym_mem : ym ∈ Set.Ioo (D.a k) (D.b k) := by
      have hφm : ym = D.c k + D.M k * (xm - D.p k.castSucc) :=
        hφ_aff xm (Ioo_subset_Icc_self hxm_k)
      rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
      · have hlt : D.dv k < D.c k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
        rw [D.a_def, D.b_def, min_eq_right hlt.le, max_eq_left hlt.le]
        exact ⟨by nlinarith [hxm_k.2], by nlinarith [hxm_k.1]⟩
      · have hlt : D.c k < D.dv k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
        rw [D.a_def, D.b_def, min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨by nlinarith [hxm_k.1], by nlinarith [hxm_k.2]⟩
    have hym01 : ym ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(D.a_lt_b_and_mem_Icc k).1.trans_lt hym_mem.1 |>.le,
       hym_mem.2.trans_le (D.a_lt_b_and_mem_Icc k).2.2.1⟩
    obtain ⟨j, hj_ym, _⟩ := sd.hq_sub.isIntervalSubdivision.existsUnique_mem_Ico hym01
    have hnot_pre (y : ℝ) (hy : y ∈ bFin D) (hyab : y ∈ Set.Icc (D.a k) (D.b k)) :
        y ∉ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ)) := by
      intro hy_u
      let x₀ : ℝ := D.p k.castSucc + (y - D.c k) / D.M k
      have hx₀_k : x₀ ∈ Set.Icc (D.p k.castSucc) (D.p k.succ) := by
        rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
        · have hlt : D.dv k < D.c k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
          rw [D.a_def, D.b_def, min_eq_right hlt.le, max_eq_left hlt.le] at hyab
          have hlo : 0 ≤ (y - D.c k) / D.M k :=
            div_nonneg_of_nonpos (sub_nonpos.mpr hyab.2) hmneg.le
          have hhi : (y - D.c k) / D.M k ≤ D.p k.succ - D.p k.castSucc :=
            (div_le_iff_of_neg hmneg).mpr (by nlinarith [hyab.1])
          exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
        · have hlt : D.c k < D.dv k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
          rw [D.a_def, D.b_def, min_eq_left hlt.le, max_eq_right hlt.le] at hyab
          have hlo : 0 ≤ (y - D.c k) / D.M k := div_nonneg (sub_nonneg.mpr hyab.1) hmpos.le
          have hhi : (y - D.c k) / D.M k ≤ D.p k.succ - D.p k.castSucc :=
            (div_le_iff₀ hmpos).mpr (by nlinarith [hyab.2])
          exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
      have hx₀_Pre : x₀ ∈ Pre_fin := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, y),
          Finset.mem_product.mpr ⟨Finset.mem_univ k, hy⟩, ?_⟩)
        dsimp only
        exact congrArg Subtype.val (Set.projIcc_of_mem (D.hp_sub.apply_castSucc_lt_succ k).le hx₀_k)
      have hφx0 : φ x₀ = y := by
        rw [hφ_aff x₀ hx₀_k]; dsimp [x₀]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (D.hM_ne k)]
        ring
      have hφ_eq (x : ℝ) (hx : x ∈ Set.Icc (s r.castSucc) (s r.succ)) :
          φ x = D.c k + D.M k * (x - D.p k.castSucc) := hφ_aff x (hsub_k hx)
      have hx0_r : x₀ ∈ Set.Ioo (s r.castSucc) (s r.succ) := by
        rw [hφ_eq (s r.castSucc) ⟨le_rfl, (hs_sub.apply_castSucc_lt_succ r).le⟩,
          hφ_eq (s r.succ) ⟨(hs_sub.apply_castSucc_lt_succ r).le, le_rfl⟩, ← hφx0,
          hφ_aff x₀ hx₀_k] at hy_u
        rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
        · have hlt : D.c k + D.M k * (s r.succ - D.p k.castSucc) <
              D.c k + D.M k * (s r.castSucc - D.p k.castSucc) := by
            nlinarith [hs_sub.apply_castSucc_lt_succ r]
          rw [Set.uIoo_of_gt hlt] at hy_u
          exact ⟨by nlinarith [hy_u.2], by nlinarith [hy_u.1]⟩
        · have hlt : D.c k + D.M k * (s r.castSucc - D.p k.castSucc) <
              D.c k + D.M k * (s r.succ - D.p k.castSucc) := by
            nlinarith [hs_sub.apply_castSucc_lt_succ r]
          rw [Set.uIoo_of_lt hlt] at hy_u
          exact ⟨by nlinarith [hy_u.1], by nlinarith [hy_u.2]⟩
      exact hnot_Ioo r hx₀_Pre hx0_r
    have hφ_img_sub : ∀ x ∈ Set.Icc (s r.castSucc) (s r.succ),
        φ x ∈ Set.Icc (sd.q j.castSucc) (sd.q j.succ) := by
      have hφ_end_ab : ∀ x ∈ Set.Icc (s r.castSucc) (s r.succ), φ x ∈ Set.Icc (D.a k) (D.b k) := by
        intro x hx
        have hxk := hsub_k hx
        rw [hφ_aff x hxk]
        rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
        · have hlt : D.dv k < D.c k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
          rw [D.a_def, D.b_def, min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨by nlinarith [hxk.2], by nlinarith [hxk.1]⟩
        · have hlt : D.c k < D.dv k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
          rw [D.a_def, D.b_def, min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨by nlinarith [hxk.1], by nlinarith [hxk.2]⟩
      have hq_ab : ∀ {t : ℝ}, t ∈ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ)) →
          t ∈ Set.Ioo (D.a k) (D.b k) := by
        intro t ht
        have h1 := hφ_end_ab (s r.castSucc) ⟨le_rfl, (hs_sub.apply_castSucc_lt_succ r).le⟩
        have h2 := hφ_end_ab (s r.succ) ⟨(hs_sub.apply_castSucc_lt_succ r).le, le_rfl⟩
        rcases mem_uIoo_iff.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact ⟨h1.1.trans_lt ht1, lt_of_lt_of_le ht2 h2.2⟩
        · exact ⟨h2.1.trans_lt ht1, lt_of_lt_of_le ht2 h1.2⟩
      have hym_u : ym ∈ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ)) := by
        change φ xm ∈ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ))
        rw [hφ_aff (s r.castSucc) (hsub_k ⟨le_rfl, (hs_sub.apply_castSucc_lt_succ r).le⟩),
          hφ_aff (s r.succ) (hsub_k ⟨(hs_sub.apply_castSucc_lt_succ r).le, le_rfl⟩),
          hφ_aff xm (Ioo_subset_Icc_self hxm_k)]
        rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
        · rw [Set.uIoo_of_gt (by nlinarith [hs_sub.apply_castSucc_lt_succ r])]
          exact ⟨by nlinarith [hxm.2], by nlinarith [hxm.1]⟩
        · rw [Set.uIoo_of_lt (by nlinarith [hs_sub.apply_castSucc_lt_succ r])]
          exact ⟨by nlinarith [hxm.1], by nlinarith [hxm.2]⟩
      have hq0_le : sd.q j.castSucc ≤ φ (s r.castSucc) ∧ sd.q j.castSucc ≤ φ (s r.succ) := by
        have hq0_mem : sd.q j.castSucc ∈ bFin D :=
          Finset.mem_coe.mp (sd.hq_range ▸ Set.mem_range_self _)
        have hj_not_lt : ¬ (sd.q j.castSucc ∈ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ))) :=
          fun hmem ↦ hnot_pre (sd.q j.castSucc) hq0_mem (Ioo_subset_Icc_self (hq_ab hmem)) hmem
        rcases mem_uIoo_iff.mp hym_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnot' : sd.q j.castSucc ≤ φ (s r.castSucc) := by
            by_contra! hgt
            exact hj_not_lt (mem_uIoo_iff.mpr (Or.inl ⟨hgt, lt_of_le_of_lt hj_ym.1 h2⟩))
          exact ⟨hnot', hnot'.trans (lt_trans h1 h2).le⟩
        · have hnot' : sd.q j.castSucc ≤ φ (s r.succ) := by
            by_contra! hgt
            exact hj_not_lt (mem_uIoo_iff.mpr (Or.inr ⟨hgt, lt_of_le_of_lt hj_ym.1 h2⟩))
          exact ⟨hnot'.trans (lt_trans h1 h2).le, hnot'⟩
      have hq1_ge : φ (s r.castSucc) ≤ sd.q j.succ ∧ φ (s r.succ) ≤ sd.q j.succ := by
        have hq1_mem : sd.q j.succ ∈ bFin D :=
          Finset.mem_coe.mp (sd.hq_range ▸ Set.mem_range_self _)
        have hj_not_lt : ¬ (sd.q j.succ ∈ Set.uIoo (φ (s r.castSucc)) (φ (s r.succ))) :=
          fun hmem ↦ hnot_pre (sd.q j.succ) hq1_mem (Ioo_subset_Icc_self (hq_ab hmem)) hmem
        rcases mem_uIoo_iff.mp hym_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnot' : φ (s r.succ) ≤ sd.q j.succ := by
            by_contra! hlt
            exact hj_not_lt (mem_uIoo_iff.mpr (Or.inl ⟨lt_trans h1 hj_ym.2, hlt⟩))
          exact ⟨(lt_trans h1 h2).le.trans hnot', hnot'⟩
        · have hnot' : φ (s r.castSucc) ≤ sd.q j.succ := by
            by_contra! hlt
            exact hj_not_lt (mem_uIoo_iff.mpr (Or.inr ⟨lt_trans h1 hj_ym.2, hlt⟩))
          exact ⟨hnot', (lt_trans h1 h2).le.trans hnot'⟩
      intro x hx
      have hmem_u : φ x ∈ Set.uIcc (φ (s r.castSucc)) (φ (s r.succ)) := by
        rw [hφ_aff x (hsub_k hx),
          hφ_aff (s r.castSucc) (hsub_k ⟨le_rfl, (hs_sub.apply_castSucc_lt_succ r).le⟩),
          hφ_aff (s r.succ) (hsub_k ⟨(hs_sub.apply_castSucc_lt_succ r).le, le_rfl⟩)]
        rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
        · rw [Set.uIcc_of_gt (by nlinarith [hs_sub.apply_castSucc_lt_succ r])]
          exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
        · rw [Set.uIcc_of_lt (by nlinarith [hs_sub.apply_castSucc_lt_succ r])]
          exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      exact Set.uIcc_subset_Icc ⟨hq0_le.1, hq1_ge.1⟩ ⟨hq0_le.2, hq1_ge.2⟩ hmem_u
    refine ⟨sd.m j * D.M k, mul_ne_zero (sd.hm_pos j).ne' (D.hM_ne k), fun x hx ↦ ?_⟩
    have hx_s : s r.castSucc ∈ Set.Icc (s r.castSucc) (s r.succ) :=
      ⟨le_rfl, (hs_sub.apply_castSucc_lt_succ r).le⟩
    rw [D.hCompLift_eq_on_cell k x (hsub_k hx),
      D.hCompLift_eq_on_cell k (s r.castSucc) (hsub_k hx_s),
      sd.haff j (φ x) (hφ_img_sub x hx),
      sd.haff j (φ (s r.castSucc)) (hφ_img_sub (s r.castSucc) hx_s),
      hφ_aff x (hsub_k hx), hφ_aff (s r.castSucc) (hsub_k hx_s)]
    ring
  exact isPiecewiseAffineLift_iff.mpr
    ⟨D.continuous_hCompLift_of_data, ⟨D.d, hCompLift_add_one F D.hdeg⟩, N, s,
      fun r ↦ (hpiece r).choose, hs_sub, fun r ↦ (hpiece r).choose_spec⟩

/-- Lemma 13 `(iv)`: `hCompLift F` belongs to `IsCircleLMPLift`. -/
theorem isCircleLMPLift_hCompLift_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    IsCircleLMPLift (hCompLift F) := by
  have hpa := D.isPiecewiseAffineLift_hCompLift_of_data
  rw [isPiecewiseAffineLift_iff] at hpa
  exact isCircleLMPLift_iff_liftRep.mpr
    ⟨hpa.1, hpa.2.1, D.measurePreserving_liftRep_hCompLift_of_data⟩

end WrapStructureAndPiecewiseAffine

end InTildeF0Data

section InTildeF0Lemma31Part1API

/-- Lemma 13 `(i)`: `liftRep (hCompLift F)` preserves Lebesgue measure on `[0, 1)`. -/
theorem InTildeF0.measurePreserving_liftRep_hCompLift {F : ℝ → ℝ} (hF : InTildeF0 F) :
    ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
      volume (liftRep (hCompLift F) ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A :=
  hF.data.measurePreserving_liftRep_hCompLift_of_data

/-- On `ℝ`, `liftRep (hCompLift F) x = outerHomeo F (liftRep F x)`. -/
theorem InTildeF0.liftRep_hCompLift_eq_outerHomeo {F : ℝ → ℝ} (hF : InTildeF0 F) (x : ℝ) :
    liftRep (hCompLift F) x = outerHomeo F (liftRep F x) :=
  hF.data.liftRep_hCompLift_eq_outerHomeo x

/-- Lemma 13 `(ii)`: `liftRep (hCompLift F) x = 0 ↔ liftRep F x = 0`. -/
theorem InTildeF0.liftRep_hCompLift_eq_zero_iff {F : ℝ → ℝ} (hF : InTildeF0 F) (x : ℝ) :
    liftRep (hCompLift F) x = 0 ↔ liftRep F x = 0 :=
  hF.data.liftRep_hCompLift_eq_zero_iff x

/-- Lemma 13 `(iii)`: `hCompLift F` is piecewise affine, continuous, and satisfies
`hCompLift F 1 = hCompLift F 0 + d`. -/
theorem InTildeF0.isPiecewiseAffineLift_hCompLift {F : ℝ → ℝ} (hF : InTildeF0 F) :
    IsPiecewiseAffineLift (hCompLift F) :=
  hF.data.isPiecewiseAffineLift_hCompLift_of_data

/-- Left-hand limit formulation of Lemma 13 `(iii)`: `Tendsto (hCompLift F) (𝓝[<] 1) ...`. -/
theorem InTildeF0.tendsto_hCompLift_one_left {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Tendsto (hCompLift F) (𝓝[<] (1 : ℝ)) (𝓝 (hCompLift F 0 + (circleLiftDegree F : ℝ))) := by
  have hcont := hF.continuous_hCompLift
  have h1 : hCompLift F 1 = hCompLift F 0 + (circleLiftDegree F : ℝ) := by
    have hD := hF.data
    have hdeg := hCompLift_add_one F hD.hdeg 0
    have hd : hD.d = circleLiftDegree F :=
      eq_circleLiftDegree_of_map_add_one hD.hdeg
    simpa [hd] using hdeg
  rw [← h1]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Lemma 13 `(iv)`: `hCompLift F` belongs to `IsCircleLMPLift`. -/
theorem InTildeF0.isCircleLMPLift_hCompLift {F : ℝ → ℝ} (hF : InTildeF0 F) :
    IsCircleLMPLift (hCompLift F) :=
  hF.data.isCircleLMPLift_hCompLift_of_data

end InTildeF0Lemma31Part1API

end Papers.arxiv_2104_03999
