module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Parameter-Space Ergodicity Volumes (Section 2)

This module formalizes the exact Lebesgue volume statements in Section 2 (``,
line 258) of Choi (2021) for the parameter-space ergodicity condition `\eqref{erg-ineq}`:
1. For $\gamma = 1/2$, the subset of $[0, 1]^4$ satisfying `ergodicityCondition p (1 / 2)` has
   4-dimensional Lebesgue volume $5/6$.
2. When $p_1 = p_2$ and $0 < \gamma < 1$, the subset of $[0, 1]^3$ satisfying
   `ergodicityCondition ![p_0, p_1, p_1, p_3] \gamma` has 3-dimensional Lebesgue volume $3/4$ if
   and only if $1/3 \le \gamma$ (in particular, $3/4$ when $\gamma = 1/2$).

## Main declarations

- `Papers.arxiv_2101_01778.volume_ergodicityCondition_half` (and real-valued
  `volume_real_ergodicityCondition_half`): 4D Lebesgue volume $5/6$ for $\gamma = 1/2$ on
  $[0, 1]^4$.
- `Papers.arxiv_2101_01778.volume_ergodicityCondition_sym_eq_three_quarters_iff` (and
  `volume_real_ergodicityCondition_sym_eq_three_quarters_iff`): characterization of volume $3/4$
  on $[0, 1]^3$ (`p_1 = p_2`) by $1/3 \le \gamma$ for $\gamma \in (0, 1)$.
- `Papers.arxiv_2101_01778.volume_ergodicityCondition_sym_half`: specialization giving 3D volume
  $3/4$ at $\gamma = 1/2$ when $p_1 = p_2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- Section 2 (line 258): `volume_ergodicityCondition_half`, `volume_real_ergodicityCondition_half`,
  `volume_ergodicityCondition_sym_eq_three_quarters_iff`,
  `volume_real_ergodicityCondition_sym_eq_three_quarters_iff`,
  `volume_ergodicityCondition_sym_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-! ### Auxiliary measure-preserving and nested-integral identities -/

section Helpers

private def boxIcc (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

private def boxIoo (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

private def boxIoc (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1

private theorem mem_boxIcc_iff {n : ℕ} (p : Fin n → ℝ) :
    p ∈ boxIcc n ↔ ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [boxIcc, mem_pi, mem_univ, true_implies]

private theorem boxIoo_subset_boxIcc (n : ℕ) : boxIoo n ⊆ boxIcc n :=
  fun _ hp i hi ↦ Ioo_subset_Icc_self (hp i hi)

private theorem boxIoo_subset_boxIoc (n : ℕ) : boxIoo n ⊆ boxIoc n :=
  fun _ hp i hi ↦ Ioo_subset_Ioc_self (hp i hi)

private theorem measurableSet_boxIoo (n : ℕ) : MeasurableSet (boxIoo n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

private theorem measurableSet_boxIoc (n : ℕ) : MeasurableSet (boxIoc n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private theorem volume_boxIcc (n : ℕ) : (volume (boxIcc n) : ℝ≥0∞) = 1 := by
  rw [boxIcc, volume_pi_pi]
  simp [Real.volume_Icc]

private theorem volume_boxIoo (n : ℕ) : (volume (boxIoo n) : ℝ≥0∞) = 1 := by
  rw [boxIoo, Real.volume_pi_Ioo]
  simp

private theorem volume_boxIoc (n : ℕ) : (volume (boxIoc n) : ℝ≥0∞) = 1 := by
  rw [boxIoc, Real.volume_pi_Ioc]
  simp

private theorem volume_inter_boxIoo_eq_boxIcc {n : ℕ} {S : Set (Fin n → ℝ)} :
    volume (S ∩ boxIoo n) = volume (S ∩ boxIcc n) := by
  have hdiff : volume (boxIcc n \ boxIoo n) = 0 := by
    rw [measure_sdiff (boxIoo_subset_boxIcc n) (measurableSet_boxIoo n).nullMeasurableSet
      (by rw [volume_boxIoo n]; exact ENNReal.one_ne_top),
      volume_boxIcc n, volume_boxIoo n, tsub_self]
  refine le_antisymm
    (measure_mono (inter_subset_inter_right S (boxIoo_subset_boxIcc n))) ?_
  calc
    volume (S ∩ boxIcc n)
      ≤ volume ((S ∩ boxIoo n) ∪ (boxIcc n \ boxIoo n)) :=
        measure_mono fun p ⟨hpS, hpI⟩ ↦ by
          by_cases hpo : p ∈ boxIoo n
          · exact Or.inl ⟨hpS, hpo⟩
          · exact Or.inr ⟨hpI, hpo⟩
    _ ≤ volume (S ∩ boxIoo n) + volume (boxIcc n \ boxIoo n) := measure_union_le _ _
    _ = volume (S ∩ boxIoo n) := by rw [hdiff, add_zero]

private theorem volume_inter_boxIoo_eq_boxIoc {n : ℕ} {S : Set (Fin n → ℝ)} :
    volume (S ∩ boxIoo n) = volume (S ∩ boxIoc n) := by
  have hdiff : volume (boxIoc n \ boxIoo n) = 0 := by
    rw [measure_sdiff (boxIoo_subset_boxIoc n) (measurableSet_boxIoo n).nullMeasurableSet
      (by rw [volume_boxIoo n]; exact ENNReal.one_ne_top),
      volume_boxIoc n, volume_boxIoo n, tsub_self]
  refine le_antisymm
    (measure_mono (inter_subset_inter_right S (boxIoo_subset_boxIoc n))) ?_
  calc
    volume (S ∩ boxIoc n)
      ≤ volume ((S ∩ boxIoo n) ∪ (boxIoc n \ boxIoo n)) :=
        measure_mono fun p ⟨hpS, hpI⟩ ↦ by
          by_cases hpo : p ∈ boxIoo n
          · exact Or.inl ⟨hpS, hpo⟩
          · exact Or.inr ⟨hpI, hpo⟩
    _ ≤ volume (S ∩ boxIoo n) + volume (boxIoc n \ boxIoo n) := measure_union_le _ _
    _ = volume (S ∩ boxIoo n) := by rw [hdiff, add_zero]

end Helpers

/-! ### 4D volume $5/6$ at $\gamma = 1/2$ -/

section FourDimensionalVolume

private def failHalfOne : Set (Fin 4 → ℝ) :=
  {p | p ∈ boxIoc 4 ∧ 1 ≤ 2 * p 0 - p 1 - p 2}

private def failHalfOneO : Set (Fin 4 → ℝ) :=
  {p | p ∈ boxIoo 4 ∧ 1 ≤ 2 * p 0 - p 1 - p 2}

private def failHalfFourO : Set (Fin 4 → ℝ) :=
  {p | p ∈ boxIoo 4 ∧ 1 ≤ p 1 + p 2 - 2 * p 3}

private theorem measurableSet_failHalfOneO : MeasurableSet failHalfOneO :=
  (measurableSet_boxIoo 4).inter
    (isClosed_le (continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (1 : ℝ))
      (((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)).sub
        (continuous_apply 2))).measurableSet

private theorem measurableSet_failHalfFourO : MeasurableSet failHalfFourO :=
  (measurableSet_boxIoo 4).inter
    (isClosed_le (continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (1 : ℝ))
      (((continuous_apply 1).add (continuous_apply 2)).sub
        (continuous_const.mul (continuous_apply 3)))).measurableSet

private theorem not_ergodicityCondition_half_iff_of_mem_boxIoo {p : Fin 4 → ℝ}
    (hp : p ∈ boxIoo 4) :
    ¬ ergodicityCondition p (1 / 2) ↔ p ∈ failHalfOneO ∨ p ∈ failHalfFourO := by
  have hp0 : 0 < p 0 ∧ p 0 < 1 := hp 0 (mem_univ _)
  have hp1 : 0 < p 1 ∧ p 1 < 1 := hp 1 (mem_univ _)
  have hp2 : 0 < p 2 ∧ p 2 < 1 := hp 2 (mem_univ _)
  have hp3 : 0 < p 3 ∧ p 3 < 1 := hp 3 (mem_univ _)
  rw [ergodicityCondition_iff]
  simp only [failHalfOneO, failHalfFourO, mem_ofPred_eq, hp, true_and, not_lt]
  let a : ℝ := (1 / 2 : ℝ) / 2 + (1 - 1 / 2) * (p 0 - p 1)
  let b : ℝ := (1 / 2 : ℝ) / 2 + (1 - 1 / 2) * (p 2 - p 3)
  let c : ℝ := (1 / 2 : ℝ) / 2 + (1 - 1 / 2) * (p 0 - p 2)
  let d : ℝ := (1 / 2 : ℝ) / 2 + (1 - 1 / 2) * (p 1 - p 3)
  have hbound : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      let z := (1 / 2 : ℝ) / 2 + (1 - 1 / 2) * (x - y)
      |z| < 3 / 4 ∧ (z ≤ 0 → |z| ≤ 1 / 4) := fun x y hx0 hx1 hy0 hy1 ↦
    ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, fun hle ↦ abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hpair : ∀ {u v : ℝ}, (|u| < 3 / 4 ∧ (u ≤ 0 → |u| ≤ 1 / 4)) →
      (|v| < 3 / 4 ∧ (v ≤ 0 → |v| ≤ 1 / 4)) → u + v < 1 → |u| + |v| < 1 := by
    intro u v hu hv huv
    rcases le_total u 0 with hu0 | hu0 <;> rcases le_total v 0 with hv0 | hv0
    · linarith [hu.2 hu0, hv.2 hv0]
    · linarith [hu.2 hu0, abs_of_nonneg hv0, hv.1, abs_lt.mp hv.1]
    · linarith [abs_of_nonneg hu0, hu.1, abs_lt.mp hu.1, hv.2 hv0]
    · rw [abs_of_nonneg hu0, abs_of_nonneg hv0]; exact huv
  have ha := hbound (p 0) (p 1) hp0.1 hp0.2 hp1.1 hp1.2
  have hb := hbound (p 2) (p 3) hp2.1 hp2.2 hp3.1 hp3.2
  have hc := hbound (p 0) (p 2) hp0.1 hp0.2 hp2.1 hp2.2
  have hd := hbound (p 1) (p 3) hp1.1 hp1.2 hp3.1 hp3.2
  constructor
  · intro hge
    by_contra hnone
    push Not at hnone
    have hac : |a| + |c| < 1 := hpair ha hc (by dsimp [a, c]; linarith [hnone.1])
    have had : |a| + |d| < 1 := hpair ha hd (by dsimp [a, d]; linarith)
    have hbc : |b| + |c| < 1 := hpair hb hc (by dsimp [b, c]; linarith)
    have hbd : |b| + |d| < 1 := hpair hb hd (by dsimp [b, d]; linarith [hnone.2])
    have hlt : max |a| |b| + max |c| |d| < 1 := by
      rcases le_total |a| |b| with hab | hab <;> rcases le_total |c| |d| with hcd | hcd
      · rw [max_eq_right hab, max_eq_right hcd]; exact hbd
      · rw [max_eq_right hab, max_eq_left hcd]; exact hbc
      · rw [max_eq_left hab, max_eq_right hcd]; exact had
      · rw [max_eq_left hab, max_eq_left hcd]; exact hac
    change 1 ≤ max |a| |b| + max |c| |d| at hge
    linarith
  · rintro (h1 | h4)
    · have hsum : a + c ≥ 1 := by dsimp only [a, c]; linarith
      change 1 ≤ max |a| |b| + max |c| |d|
      exact le_trans hsum (add_le_add ((le_abs_self a).trans (le_max_left _ _))
        ((le_abs_self c).trans (le_max_left _ _)))
    · have hsum : b + d ≥ 1 := by dsimp only [b, d]; linarith
      change 1 ≤ max |a| |b| + max |c| |d|
      exact le_trans hsum (add_le_add ((le_abs_self b).trans (le_max_right _ _))
        ((le_abs_self d).trans (le_max_right _ _)))

private theorem disjoint_failHalfOneO_failHalfFourO :
    Disjoint failHalfOneO failHalfFourO := by
  rw [Set.disjoint_iff]
  rintro p ⟨⟨hp, h1⟩, ⟨_, h4⟩⟩
  have hp0 := hp 0 (mem_univ _)
  have hp3 := hp 3 (mem_univ _)
  rw [mem_Ioo] at hp0 hp3
  linarith

private theorem volume_failHalfOne : volume failHalfOne = ENNReal.ofReal (1 / 12) := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) := TauCeti.finFourArrow '' failHalfOne
  have hS_eq : S =
      {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Ioc (1 / 2) 1 ∧ q.2.1 ∈ Ioc 0 (2 * q.1 - 1) ∧
        q.2.2.1 ∈ Ioc 0 (2 * q.1 - 1 - q.2.1) ∧ q.2.2.2 ∈ Ioc 0 1} := by
    ext ⟨x0, x1, x2, x3⟩
    simp only [S, mem_image, failHalfOne, mem_ofPred_eq, boxIoc, mem_pi, mem_univ,
      forall_const, mem_Ioc]
    constructor
    · rintro ⟨p, ⟨hp, hcond⟩, hpeq⟩
      rw [TauCeti.finFourArrow_apply] at hpeq
      have h0 : p 0 = x0 := congrArg (fun t : ℝ × ℝ × ℝ × ℝ ↦ t.1) hpeq
      have h1 : p 1 = x1 := congrArg (fun t : ℝ × ℝ × ℝ × ℝ ↦ t.2.1) hpeq
      have h2 : p 2 = x2 := congrArg (fun t : ℝ × ℝ × ℝ × ℝ ↦ t.2.2.1) hpeq
      have h3 : p 3 = x3 := congrArg (fun t : ℝ × ℝ × ℝ × ℝ ↦ t.2.2.2) hpeq
      have hx0 := h0 ▸ hp 0
      have hx1 := h1 ▸ hp 1
      have hx2 := h2 ▸ hp 2
      have hx3 := h3 ▸ hp 3
      rw [h0, h1, h2] at hcond
      refine ⟨⟨by linarith, hx0.2⟩, ⟨hx1.1, by linarith⟩, ⟨hx2.1, by linarith⟩, hx3⟩
    · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, hx3⟩
      refine ⟨![x0, x1, x2, x3], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · fin_cases i <;> dsimp
        · exact ⟨by linarith, hx0b⟩
        · exact ⟨hx1a, by linarith⟩
        · exact ⟨hx2a, by linarith⟩
        · exact hx3
      · simp; linarith
      · simp [TauCeti.finFourArrow_apply]
  have hmp : MeasurePreserving (TauCeti.finFourArrow (β := ℝ)) volume volume := by
    have h := TauCeti.measurePreserving_finFourArrow (volume : Measure ℝ)
    rw [MeasureTheory.volume_pi, Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ),
      Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    exact h
  have hpre : TauCeti.finFourArrow ⁻¹' S = failHalfOne :=
    (TauCeti.finFourArrow.toEquiv).preimage_image failHalfOne
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have h0 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Ioc (1 / 2) 1} :=
      measurableSet_Ioc.preimage measurable_fst
    have h1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | 0 < q.2.1 ∧ q.2.1 ≤ 2 * q.1 - 1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd)
          ((measurable_const.mul measurable_fst).sub measurable_const))
    have h2 : MeasurableSet
        {q : ℝ × ℝ × ℝ × ℝ | 0 < q.2.2.1 ∧ q.2.2.1 ≤ 2 * q.1 - 1 - q.2.1} :=
      (measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
        (measurableSet_le (measurable_fst.comp (measurable_snd.comp measurable_snd))
          (((measurable_const.mul measurable_fst).sub measurable_const).sub
            (measurable_fst.comp measurable_snd)))
    have h3 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.2 ∈ Ioc 0 1} :=
      measurableSet_Ioc.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact h0.inter (h1.inter (h2.inter h3))
  have hvol : volume failHalfOne = volume S := by
    rw [← hpre, ← hmp.measure_preimage hS_meas.nullMeasurableSet]
  rw [hvol]
  have hint_eq : (volume S).toReal = 1 / 12 := by
    have hlt_top : volume S ≠ ⊤ := by
      rw [← hvol]
      exact ne_top_of_le_ne_top (by rw [volume_boxIoc 4]; exact ENNReal.one_ne_top)
        (measure_mono fun p hp ↦ hp.1)
    rw [← measureReal_def, ← integral_indicator_one hS_meas]
    have hvol_prod : (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = volume.prod volume :=
      Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ)
    have hlt_prod : (volume.prod volume) S ≠ ⊤ := by rwa [← hvol_prod]
    have hint : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (volume.prod volume) := by
      rw [integrable_indicator_iff hS_meas]
      exact integrableOn_const (C := (1 : ℝ)) hlt_prod (by simp)
    change ∫ z : ℝ × ℝ × ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) z = 1 / 12
    rw [hvol_prod, integral_prod _ hint]
    have hind : ∀ x0 : ℝ,
        (∫ w : ℝ × ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (x0, w)) =
          if x0 ∈ Ioc (1 / 2 : ℝ) 1 then ((2 * x0 - 1) ^ 2 / 2 : ℝ) else 0 := by
      intro x0
      by_cases hx0 : x0 ∈ Ioc (1 / 2 : ℝ) 1
      · simp only [hx0, ↓reduceIte]
        let S1 : Set (ℝ × ℝ × ℝ) :=
          {w | w.1 ∈ Ioc 0 (2 * x0 - 1) ∧ w.2.1 ∈ Ioc 0 (2 * x0 - 1 - w.1) ∧ w.2.2 ∈ Ioc 0 1}
        have hsub_ind : (fun w : ℝ × ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x0, w)) =
            S1.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ⟨x1, x2, x3⟩
          rw [hS_eq]
          simp only [S1, indicator_apply, mem_ofPred_eq, hx0, true_and]
        have hS1_sub : S1 ⊆ Ioc 0 1 ×ˢ Ioc 0 1 ×ˢ Ioc 0 1 := by
          rintro ⟨x1, x2, x3⟩ ⟨hx1, hx2, hx3⟩
          refine ⟨⟨hx1.1, hx1.2.trans (by linarith [hx0.2])⟩,
            ⟨hx2.1, hx2.2.trans (by linarith [hx0.2, hx1.1])⟩, hx3⟩
        have hS1_meas : MeasurableSet S1 :=
          (measurableSet_Ioc.preimage measurable_fst).inter
            ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
              (measurableSet_le (measurable_fst.comp measurable_snd)
                (measurable_const.sub measurable_fst))
            |>.inter (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd)))
        have hS1_fin : (volume S1) ≠ ⊤ := by
          refine ne_top_of_le_ne_top ?_ (measure_mono hS1_sub)
          rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod,
            Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc]
          simp
        have hvol_prod1 : (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume :=
          Measure.volume_eq_prod ℝ (ℝ × ℝ)
        have hS1_fin_prod : (volume.prod volume) S1 ≠ ⊤ := by rwa [← hvol_prod1]
        have hint1 : Integrable (S1.indicator (fun _ ↦ (1 : ℝ))) (volume.prod volume) := by
          rw [integrable_indicator_iff hS1_meas]
          exact integrableOn_const (C := (1 : ℝ)) hS1_fin_prod (by simp)
        rw [hsub_ind, hvol_prod1, integral_prod _ hint1]
        have hind1 : ∀ x1 : ℝ,
            (∫ u : ℝ × ℝ, S1.indicator (fun _ ↦ (1 : ℝ)) (x1, u)) =
              if x1 ∈ Ioc 0 (2 * x0 - 1) then (2 * x0 - 1 - x1 : ℝ) else 0 := by
          intro x1
          by_cases hx1 : x1 ∈ Ioc 0 (2 * x0 - 1)
          · simp only [hx1, ↓reduceIte]
            let T2 : Set (ℝ × ℝ) := Ioc 0 (2 * x0 - 1 - x1) ×ˢ Ioc 0 1
            have hT2_eq : (fun u : ℝ × ℝ ↦ S1.indicator (fun _ ↦ (1 : ℝ)) (x1, u)) =
                T2.indicator (fun _ ↦ (1 : ℝ)) := by
              ext ⟨x2, x3⟩
              simp only [S1, T2, indicator_apply, mem_ofPred_eq, mem_prod, hx1, true_and]
            rw [hT2_eq, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
              setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
              Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
              ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
              Real.volume_real_Ioc_of_le (by linarith [hx1.2]),
              Real.volume_real_Ioc_of_le (by norm_num)]
            ring
          · simp only [hx1, ↓reduceIte]
            have hzero : (fun u : ℝ × ℝ ↦ S1.indicator (fun _ ↦ (1 : ℝ)) (x1, u)) = 0 := by
              ext ⟨x2, x3⟩
              simp only [S1, indicator_apply, mem_ofPred_eq, Pi.zero_apply]
              split_ifs with h
              · exact absurd h.1 hx1
              · rfl
            rw [hzero]; simp
        simp_rw [hind1]
        have hIoc1 : (fun x1 : ℝ ↦ if x1 ∈ Ioc 0 (2 * x0 - 1) then (2 * x0 - 1 - x1 : ℝ) else 0) =
            (Ioc 0 (2 * x0 - 1)).indicator (fun x1 ↦ 2 * x0 - 1 - x1) := by
          ext x1; simp [indicator_apply]
        rw [hIoc1, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [hx0.1])]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * x0 - 1),
            HasDerivAt (fun s ↦ -((2 * x0 - 1 - s) ^ 2 / 2)) (2 * x0 - 1 - t) t := by
          intro t _
          have h :=
            (((hasDerivAt_const t (2 * x0 - 1)).sub (hasDerivAt_id t)).pow 2).div_const 2 |>.neg
          exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
            ).congr_deriv (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.sub continuous_id).continuousOn.intervalIntegrable)]
        ring
      · simp only [hx0, ↓reduceIte]
        have hzero : (fun w : ℝ × ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x0, w)) = 0 := by
          ext ⟨x1, x2, x3⟩
          rw [hS_eq]
          simp only [indicator_apply, mem_ofPred_eq, Pi.zero_apply]
          split_ifs with h
          · exact absurd h.1 hx0
          · rfl
        rw [hzero]; simp
    simp_rw [hind]
    have hIoc0 : (fun x0 : ℝ ↦ if x0 ∈ Ioc (1 / 2 : ℝ) 1 then ((2 * x0 - 1) ^ 2 / 2 : ℝ) else 0) =
        (Ioc (1 / 2 : ℝ) 1).indicator (fun x0 ↦ (2 * x0 - 1) ^ 2 / 2) := by
      ext x0; simp [indicator_apply]
    rw [hIoc0, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s ↦ (2 * s - 1) ^ 3 / 12) ((2 * t - 1) ^ 2 / 2) t := by
      intro t _
      have h := ((((hasDerivAt_id t).const_mul 2).sub_const 1).pow 3).div_const 12
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        ).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ (2 * x - 1) ^ 2 / 2).continuousOn.intervalIntegrable)]
    norm_num
  have hfin : volume S ≠ ⊤ := by
    rw [← hvol]
    exact ne_top_of_le_ne_top (by rw [volume_boxIoc 4]; exact ENNReal.one_ne_top)
      (measure_mono fun p hp ↦ hp.1)
  rw [← ENNReal.ofReal_toReal hfin, hint_eq]

private theorem volume_failHalfFourO : volume failHalfFourO = ENNReal.ofReal (1 / 12) := by
  let revFlip : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p i ↦ 1 - p ⟨3 - i.1, by omega⟩
  have hmp : MeasurePreserving revFlip volume volume := by
    let revIdx : Fin 4 ≃ Fin 4 :=
      { toFun := fun i ↦ ⟨3 - i.1, by omega⟩
        invFun := fun i ↦ ⟨3 - i.1, by omega⟩
        left_inv := fun i ↦ by ext; dsimp only; omega
        right_inv := fun i ↦ by ext; dsimp only; omega }
    let comp1 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p i ↦ 1 - p i
    let comp2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) revIdx
    have hcomp : revFlip = comp1 ∘ comp2 := by
      ext p i
      dsimp only [revFlip, Function.comp_apply, comp1, comp2]
      rw [MeasurableEquiv.coe_piCongrLeft]
      conv_rhs =>
        rw [show i = revIdx ⟨3 - i.1, by omega⟩ from by ext; dsimp [revIdx]; omega,
          Equiv.piCongrLeft_apply_apply]
    have hmp1 : MeasurePreserving comp1 volume volume := by
      rw [volume_pi]
      exact measurePreserving_pi (fun _ ↦ (volume : Measure ℝ))
        (fun _ ↦ (volume : Measure ℝ))
        fun _ ↦ (volume : Measure ℝ).measurePreserving_sub_left 1
    have hmp2 : MeasurePreserving comp2 volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) revIdx
    rw [hcomp]
    exact hmp1.comp hmp2
  have himg : revFlip ⁻¹' failHalfOneO = failHalfFourO := by
    ext p
    simp only [mem_preimage, failHalfOneO, failHalfFourO, mem_ofPred_eq, boxIoo, mem_pi,
      mem_univ, forall_const, mem_Ioo]
    constructor
    · rintro ⟨hp, hcond⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hrev := hp ⟨3 - i.1, by omega⟩
        dsimp only [revFlip] at hrev
        have hieq : (⟨3 - (⟨3 - i.1, by omega⟩ : Fin 4).1, by omega⟩ : Fin 4) = i := by
          ext; dsimp only; omega
        rw [hieq] at hrev
        exact ⟨by linarith [hrev.2], by linarith [hrev.1]⟩
      · change 1 ≤ 2 * (1 - p 3) - (1 - p 2) - (1 - p 1) at hcond
        linarith
    · rintro ⟨hp, hcond⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hp ⟨3 - i.1, by omega⟩
        dsimp only [revFlip]
        exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      · change 1 ≤ 2 * (1 - p 3) - (1 - p 2) - (1 - p 1)
        linarith
  have h1o : volume failHalfOneO = volume failHalfOne := by
    have heq1 : failHalfOneO = {p : Fin 4 → ℝ | 1 ≤ 2 * p 0 - p 1 - p 2} ∩ boxIoo 4 := by
      ext p; simp [failHalfOneO, and_comm]
    have heq2 : failHalfOne = {p : Fin 4 → ℝ | 1 ≤ 2 * p 0 - p 1 - p 2} ∩ boxIoc 4 := by
      ext p; simp [failHalfOne, and_comm]
    rw [heq1, heq2]
    exact volume_inter_boxIoo_eq_boxIoc
  rw [← himg, hmp.measure_preimage measurableSet_failHalfOneO.nullMeasurableSet, h1o,
    volume_failHalfOne]

/-- At $\gamma = 1/2$, the subset of $[0, 1]^4$ satisfying `ergodicityCondition p (1 / 2)` has
4-dimensional Lebesgue volume $5/6$. -/
theorem volume_ergodicityCondition_half :
    volume {p : Fin 4 → ℝ | (∀ m, p m ∈ Set.Icc (0 : ℝ) 1) ∧ ergodicityCondition p (1 / 2)} =
      ENNReal.ofReal (5 / 6) := by
  have hbox : {p : Fin 4 → ℝ | (∀ m, p m ∈ Set.Icc (0 : ℝ) 1) ∧ ergodicityCondition p (1 / 2)} =
      {p : Fin 4 → ℝ | ergodicityCondition p (1 / 2)} ∩ boxIcc 4 := by
    ext p; simp [mem_boxIcc_iff, and_comm]
  rw [hbox, ← volume_inter_boxIoo_eq_boxIcc]
  have hpart : boxIoo 4 = ({p | ergodicityCondition p (1 / 2)} ∩ boxIoo 4) ∪
      (failHalfOneO ∪ failHalfFourO) := by
    ext p
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hp
      by_cases h : ergodicityCondition p (1 / 2)
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ((not_ergodicityCondition_half_iff_of_mem_boxIoo hp).mp h)
    · rintro (⟨_, hp⟩ | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
  have hdisj1 : Disjoint ({p | ergodicityCondition p (1 / 2)} ∩ boxIoo 4)
      (failHalfOneO ∪ failHalfFourO) := by
    rw [Set.disjoint_iff]
    rintro p ⟨⟨h, hp⟩, hfail⟩
    exact ((not_ergodicityCondition_half_iff_of_mem_boxIoo hp).mpr hfail) h
  have hdisj2 := disjoint_failHalfOneO_failHalfFourO
  have hsum : volume (boxIoo 4) =
      volume ({p | ergodicityCondition p (1 / 2)} ∩ boxIoo 4) +
        (volume failHalfOneO + volume failHalfFourO) := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj1 (measurableSet_failHalfOneO.union measurableSet_failHalfFourO),
      measure_union hdisj2 measurableSet_failHalfFourO]
  have h1o : volume failHalfOneO = ENNReal.ofReal (1 / 12) := by
    have heq1 : failHalfOneO = {p : Fin 4 → ℝ | 1 ≤ 2 * p 0 - p 1 - p 2} ∩ boxIoo 4 := by
      ext p; simp [failHalfOneO, and_comm]
    have heq2 : failHalfOne = {p : Fin 4 → ℝ | 1 ≤ 2 * p 0 - p 1 - p 2} ∩ boxIoc 4 := by
      ext p; simp [failHalfOne, and_comm]
    rw [heq1, volume_inter_boxIoo_eq_boxIoc, ← heq2, volume_failHalfOne]
  rw [volume_boxIoo 4, h1o, volume_failHalfFourO, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    at hsum
  have hfin : volume ({p | ergodicityCondition p (1 / 2)} ∩ boxIoo 4) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_boxIoo 4]; exact ENNReal.one_ne_top)
      (measure_mono inter_subset_right)
  have hreal : 1 =
      (volume ({p | ergodicityCondition p (1 / 2)} ∩ boxIoo 4)).toReal + (1 / 12 + 1 / 12) := by
    have ht := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_one, ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at ht
    exact ht
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  linarith

/-- Real-valued form of `volume_ergodicityCondition_half`. -/
theorem volume_real_ergodicityCondition_half :
    volume.real {p : Fin 4 → ℝ | (∀ m, p m ∈ Set.Icc (0 : ℝ) 1) ∧ ergodicityCondition p (1 / 2)} =
      5 / 6 := by
  rw [measureReal_def, volume_ergodicityCondition_half, ENNReal.toReal_ofReal (by norm_num)]

end FourDimensionalVolume

/-! ### 3D volume $3/4 \iff 1/3 \le \gamma$ when $p_1 = p_2$ -/

section ThreeDimensionalVolume

private def symUpperRegionO : Set (Fin 3 → ℝ) :=
  {q | q ∈ boxIoo 3 ∧ q 0 - q 1 < 1 / 2 ∧ q 1 - q 2 < 1 / 2}

private theorem measurableSet_symUpperRegionO : MeasurableSet symUpperRegionO :=
  (measurableSet_boxIoo 3).inter
    ((isOpen_lt ((continuous_apply 0).sub (continuous_apply 1))
        continuous_const).measurableSet.inter
      (isOpen_lt ((continuous_apply 1).sub (continuous_apply 2))
        continuous_const).measurableSet)

private theorem ergodicityCondition_sym_iff_of_mem_boxIoo {γ : ℝ} (hγ1 : γ < 1)
    (q : Fin 3 → ℝ) :
    ergodicityCondition ![q 0, q 1, q 1, q 2] γ ↔
      (-(1 + γ) / (2 * (1 - γ)) < q 0 - q 1 ∧ q 0 - q 1 < 1 / 2) ∧
      (-(1 + γ) / (2 * (1 - γ)) < q 1 - q 2 ∧ q 1 - q 2 < 1 / 2) := by
  have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
  have h2mg : 0 < 2 * (1 - γ) := by linarith
  have hdiv : ∀ t : ℝ, |γ / 2 + (1 - γ) * t| < 1 / 2 ↔
      -(1 + γ) / (2 * (1 - γ)) < t ∧ t < 1 / 2 := by
    intro t
    rw [abs_lt]
    constructor
    · rintro ⟨hlo, hhi⟩
      constructor
      · rw [div_lt_iff₀ h2mg]; linarith
      · nlinarith
    · rintro ⟨hlo, hhi⟩
      rw [div_lt_iff₀ h2mg] at hlo
      constructor
      · linarith
      · nlinarith
  have h0 : ![q 0, q 1, q 1, q 2] 0 = q 0 := rfl
  have h1 : ![q 0, q 1, q 1, q 2] 1 = q 1 := rfl
  have h2 : ![q 0, q 1, q 1, q 2] 2 = q 1 := rfl
  have h3 : ![q 0, q 1, q 1, q 2] 3 = q 2 := rfl
  rw [ergodicityCondition_iff, h0, h1, h2, h3]
  have hmax : ∀ a b : ℝ, max a b + max a b < 1 ↔ a < 1 / 2 ∧ b < 1 / 2 := by
    intro a b
    constructor
    · intro h
      have hm : max a b < 1 / 2 := by linarith
      exact ⟨(le_max_left a b).trans_lt hm, (le_max_right a b).trans_lt hm⟩
    · rintro ⟨ha, hb⟩
      have hm := max_lt ha hb
      linarith
  rw [hmax, hdiv, hdiv]

private theorem volume_symUpperRegionO : volume symUpperRegionO = ENNReal.ofReal (3 / 4) := by
  let perm01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let permMap : (Fin 3 → ℝ) → (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) perm01
  let toYxz : (Fin 3 → ℝ) → (ℝ × ℝ × ℝ) := TauCeti.finThreeArrow ∘ permMap
  let R : Set (ℝ × ℝ × ℝ) :=
    {r | r.1 ∈ Ioo 0 1 ∧ r.2.1 ∈ Ioo 0 (min 1 (r.1 + 1 / 2)) ∧
      r.2.2 ∈ Ioo (max 0 (r.1 - 1 / 2)) 1}
  have hperm01_0 : perm01.symm 0 = 1 := by decide
  have hperm01_1 : perm01.symm 1 = 0 := by decide
  have hperm01_2 : perm01.symm 2 = 2 := by decide
  have htoYxz_apply : ∀ q : Fin 3 → ℝ, toYxz q = (q 1, q 0, q 2) := by
    intro q
    change TauCeti.finThreeArrow (permMap q) = (q 1, q 0, q 2)
    rw [TauCeti.finThreeArrow_apply]
    have hm0 : permMap q 0 = q 1 := by
      simp [permMap, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hperm01_0]
    have hm1 : permMap q 1 = q 0 := by
      simp [permMap, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hperm01_1]
    have hm2 : permMap q 2 = q 2 := by
      simp [permMap, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hperm01_2]
    rw [hm0, hm1, hm2]
  have hmp1 : MeasurePreserving permMap volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) perm01
  have hmp2 : MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) volume volume := by
    have h := TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)
    rw [MeasureTheory.volume_pi, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    exact h
  have hmp : MeasurePreserving toYxz volume volume := hmp2.comp hmp1
  have hpre : toYxz ⁻¹' R = symUpperRegionO := by
    ext q
    simp only [mem_preimage, R, symUpperRegionO, mem_ofPred_eq, htoYxz_apply, boxIoo, mem_pi,
      mem_univ, forall_const, mem_Ioo, lt_min_iff, max_lt_iff]
    constructor
    · rintro ⟨hq1, ⟨hx0, hx1, hxy⟩, ⟨hz0, hzy⟩, hz1⟩
      refine ⟨fun i ↦ ?_, by linarith, by linarith⟩
      fin_cases i <;> dsimp
      · exact ⟨hx0, hx1⟩
      · exact hq1
      · exact ⟨hz0, hz1⟩
    · rintro ⟨hq, h01, h12⟩
      have h0 := hq 0
      have h1 := hq 1
      have h2 := hq 2
      exact ⟨h1, ⟨h0.1, h0.2, by linarith⟩, ⟨h2.1, by linarith⟩, h2.2⟩
  have hR_meas : MeasurableSet R := by
    have h1 : MeasurableSet {r : ℝ × ℝ × ℝ | r.1 ∈ Ioo 0 1} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet
        {r : ℝ × ℝ × ℝ | 0 < r.2.1 ∧ r.2.1 < min 1 (r.1 + 1 / 2)} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_const.min (measurable_fst.add measurable_const)))
    have h3 : MeasurableSet
        {r : ℝ × ℝ × ℝ | max 0 (r.1 - 1 / 2) < r.2.2 ∧ r.2.2 < 1} :=
      (measurableSet_lt (measurable_const.max (measurable_fst.sub measurable_const))
        (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
    exact h1.inter (h2.inter h3)
  have hvol : volume symUpperRegionO = volume R := by
    rw [← hpre, ← hmp.measure_preimage hR_meas.nullMeasurableSet]
  have hfin_sym : volume symUpperRegionO ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_boxIoo 3]; exact ENNReal.one_ne_top)
      (measure_mono fun _ h ↦ h.1)
  have hfin : volume R ≠ ⊤ := by rwa [← hvol]
  have hint_eq : (volume R).toReal = 3 / 4 := by
    rw [← measureReal_def, ← integral_indicator_one hR_meas]
    have hvol_prod : (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume :=
      Measure.volume_eq_prod ℝ (ℝ × ℝ)
    have hfin_prod : (volume.prod volume) R ≠ ⊤ := by rwa [← hvol_prod]
    have hint : Integrable (R.indicator (fun _ ↦ (1 : ℝ))) (volume.prod volume) := by
      rw [integrable_indicator_iff hR_meas]
      exact integrableOn_const (C := (1 : ℝ)) hfin_prod (by simp)
    change ∫ r : ℝ × ℝ × ℝ, R.indicator (fun _ ↦ (1 : ℝ)) r = 3 / 4
    rw [hvol_prod, integral_prod _ hint]
    have hslice : ∀ y : ℝ,
        (∫ u : ℝ × ℝ, R.indicator (fun _ ↦ (1 : ℝ)) (y, u)) =
          if y ∈ Ioo (0 : ℝ) 1 then
            (min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2)) : ℝ)
          else 0 := by
      intro y
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp only [hy, ↓reduceIte]
        let T : Set (ℝ × ℝ) := Ioo 0 (min 1 (y + 1 / 2)) ×ˢ Ioo (max 0 (y - 1 / 2)) 1
        have hT_eq : (fun u : ℝ × ℝ ↦ R.indicator (fun _ ↦ (1 : ℝ)) (y, u)) =
            T.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ⟨x, z⟩
          simp only [R, T, indicator_apply, mem_ofPred_eq, mem_prod, hy, true_and]
        have hlo1 : (0 : ℝ) ≤ min 1 (y + 1 / 2) := le_min zero_le_one (by linarith [hy.1])
        have hlo2 : max 0 (y - 1 / 2) ≤ 1 := max_le zero_le_one (by linarith [hy.2])
        rw [hT_eq, integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          Real.volume_real_Ioo_of_le hlo1, Real.volume_real_Ioo_of_le hlo2]
        simp
      · simp only [hy, ↓reduceIte]
        have hzero : (fun u : ℝ × ℝ ↦ R.indicator (fun _ ↦ (1 : ℝ)) (y, u)) = 0 := by
          ext ⟨x, z⟩
          simp only [R, indicator_apply, mem_ofPred_eq, Pi.zero_apply]
          split_ifs with h
          · exact absurd h.1 hy
          · rfl
        rw [hzero]; simp
    simp_rw [hslice]
    have hIoo_eq : (fun y : ℝ ↦
        if y ∈ Ioo (0 : ℝ) 1 then (min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2)) : ℝ) else 0) =
        (Ioo (0 : ℝ) 1).indicator (fun y ↦ min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2))) := by
      ext y; simp [indicator_apply]
    rw [hIoo_eq, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun y : ℝ ↦ min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2))) := by
      fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable)
    rw [← hsplit]
    have hleft : (∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2))) = 3 / 8 := by
      have hcongr : EqOn (fun y : ℝ ↦ min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2)))
          (fun y : ℝ ↦ y + 1 / 2) (uIcc 0 (1 / 2)) := by
        intro y hy
        dsimp only
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Icc] at hy
        rw [min_eq_right (by linarith [hy.2]), max_eq_left (by linarith [hy.2])]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun s ↦ s ^ 2 / 2 + s / 2) (t + 1 / 2) t := by
        intro t _
        have h := (((hasDerivAt_id t).pow 2).div_const 2).add ((hasDerivAt_id t).div_const 2)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          ).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.add continuous_const).continuousOn.intervalIntegrable)]
      norm_num
    have hright : (∫ y in (1 / 2 : ℝ)..(1 : ℝ),
        min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2))) = 3 / 8 := by
      have hcongr : EqOn (fun y : ℝ ↦ min 1 (y + 1 / 2) * (1 - max 0 (y - 1 / 2)))
          (fun y : ℝ ↦ 3 / 2 - y) (uIcc (1 / 2) 1) := by
        intro y hy
        dsimp only
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), mem_Icc] at hy
        rw [min_eq_left (by linarith [hy.1]), max_eq_right (by linarith [hy.1])]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun s ↦ (3 / 2 : ℝ) * s - s ^ 2 / 2) (3 / 2 - t) t := by
        intro t _
        have h := ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).sub
          (((hasDerivAt_id t).pow 2).div_const 2)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          ).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).continuousOn.intervalIntegrable)]
      norm_num
    rw [hleft, hright]
    norm_num
  rw [hvol, ← ENNReal.ofReal_toReal hfin, hint_eq]

/-- When $p_1 = p_2$ and $0 < \gamma < 1$, the subset of $[0, 1]^3$ where
`ergodicityCondition ![p_0, p_1, p_1, p_3] γ` holds has 3-dimensional Lebesgue volume $3/4$ if
and only if $1/3 \le \gamma$. -/
theorem volume_ergodicityCondition_sym_eq_three_quarters_iff {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    volume {q : Fin 3 → ℝ | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧
        ergodicityCondition ![q 0, q 1, q 1, q 2] γ} = ENNReal.ofReal (3 / 4) ↔
      1 / 3 ≤ γ := by
  let S : Set (Fin 3 → ℝ) := {q | ergodicityCondition ![q 0, q 1, q 1, q 2] γ}
  have hbox : {q : Fin 3 → ℝ | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧
      ergodicityCondition ![q 0, q 1, q 1, q 2] γ} = S ∩ boxIcc 3 := by
    ext q; simp [S, mem_boxIcc_iff, and_comm]
  rw [hbox, ← volume_inter_boxIoo_eq_boxIcc]
  have hsub : S ∩ boxIoo 3 ⊆ symUpperRegionO := by
    rintro q ⟨hqS, hqbox⟩
    have hiff := (ergodicityCondition_sym_iff_of_mem_boxIoo hγ1 q).mp hqS
    exact ⟨hqbox, hiff.1.2, hiff.2.2⟩
  constructor
  · intro hvol
    by_contra hlt
    push Not at hlt
    let a : ℝ := (1 + γ) / (2 * (1 - γ))
    have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
    have ha_gt : 1 / 2 < a := by
      dsimp only [a]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have ha_lt : a < 1 := by
      dsimp only [a]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    let f : Fin 3 → Set ℝ := ![Ioo 0 ((1 - a) / 3), Ioo ((1 + 2 * a) / 3) 1,
      Ioo ((1 + 2 * a) / 3) 1]
    let B : Set (Fin 3 → ℝ) := Set.univ.pi f
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ by
      fin_cases i <;> exact measurableSet_Ioo
    have hB_sub : B ⊆ symUpperRegionO \ (S ∩ boxIoo 3) := by
      intro q hq
      have hq0 : 0 < q 0 ∧ q 0 < (1 - a) / 3 := by
        have h := hq 0 (mem_univ 0)
        simpa [f, Matrix.cons_val_zero, mem_Ioo] using h
      have hq1 : (1 + 2 * a) / 3 < q 1 ∧ q 1 < 1 := by
        have h := hq 1 (mem_univ 1)
        simpa [f, Matrix.cons_val_one, mem_Ioo] using h
      have hq2 : (1 + 2 * a) / 3 < q 2 ∧ q 2 < 1 := by
        have h := hq 2 (mem_univ 2)
        simpa [f, mem_Ioo] using h
      have hqbox : q ∈ boxIoo 3 := fun i _ ↦ by
        fin_cases i <;> dsimp
        · exact ⟨hq0.1, by linarith⟩
        · exact ⟨by linarith, hq1.2⟩
        · exact ⟨by linarith, hq2.2⟩
      have hupper : q ∈ symUpperRegionO := ⟨hqbox, by linarith, by linarith⟩
      have hnotS : q ∉ S ∩ boxIoo 3 := by
        rintro ⟨hqS, _⟩
        have hiff := (ergodicityCondition_sym_iff_of_mem_boxIoo hγ1 q).mp hqS
        have hlo : -a < q 0 - q 1 := by
          dsimp only [a]
          rw [← neg_div]
          exact hiff.1.1
        linarith
      exact ⟨hupper, hnotS⟩
    have hB_pos : 0 < volume B := by
      dsimp only [B]
      rw [volume_pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      fin_cases i <;> dsimp [f] <;> rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] <;> linarith
    have hdisj : Disjoint (S ∩ boxIoo 3) B :=
      Set.disjoint_right.mpr fun _ hB hS ↦ (hB_sub hB).2 hS
    have hunion : (S ∩ boxIoo 3) ∪ B ⊆ symUpperRegionO :=
      Set.union_subset hsub (fun _ hB ↦ (hB_sub hB).1)
    have hle : volume (S ∩ boxIoo 3) + volume B ≤ ENNReal.ofReal (3 / 4) := by
      rw [← measure_union hdisj hB_meas, ← volume_symUpperRegionO]
      exact measure_mono hunion
    rw [hvol] at hle
    have hB_zero : volume B = 0 := by
      by_contra hne
      have hlt_top : ENNReal.ofReal (3 / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
      exact absurd hle (not_le.mpr (ENNReal.lt_add_right hlt_top hne))
    exact (ne_of_gt hB_pos) hB_zero
  · intro hge
    have heq : S ∩ boxIoo 3 = symUpperRegionO := by
      refine subset_antisymm hsub ?_
      rintro q ⟨hqbox, h01, h12⟩
      refine ⟨?_, hqbox⟩
      change ergodicityCondition ![q 0, q 1, q 1, q 2] γ
      rw [ergodicityCondition_sym_iff_of_mem_boxIoo hγ1 q]
      have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
      have hle_neg1 : -(1 + γ) / (2 * (1 - γ)) ≤ -1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hq0 := hqbox 0 (mem_univ _)
      have hq1 := hqbox 1 (mem_univ _)
      have hq2 := hqbox 2 (mem_univ _)
      rw [mem_Ioo] at hq0 hq1 hq2
      refine ⟨⟨by linarith, h01⟩, ⟨by linarith, h12⟩⟩
    rw [heq, volume_symUpperRegionO]

/-- Real-valued form of `volume_ergodicityCondition_sym_eq_three_quarters_iff`. -/
theorem volume_real_ergodicityCondition_sym_eq_three_quarters_iff {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    volume.real {q : Fin 3 → ℝ | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧
        ergodicityCondition ![q 0, q 1, q 1, q 2] γ} = 3 / 4 ↔
      1 / 3 ≤ γ := by
  have hfin : volume {q : Fin 3 → ℝ | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧
      ergodicityCondition ![q 0, q 1, q 1, q 2] γ} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by rw [volume_boxIcc 3]; exact ENNReal.one_ne_top)
      (measure_mono fun q hq ↦ (mem_boxIcc_iff q).mpr hq.1)
  rw [measureReal_def, ← volume_ergodicityCondition_sym_eq_three_quarters_iff hγ0 hγ1]
  constructor
  · intro h
    rw [← ENNReal.ofReal_toReal hfin, h]
  · intro h
    rw [h, ENNReal.toReal_ofReal (by norm_num)]

/-- At $\gamma = 1/2$ with $p_1 = p_2$, the subset of $[0, 1]^3$ satisfying
`ergodicityCondition ![p_0, p_1, p_1, p_3] (1 / 2)` has 3-dimensional Lebesgue volume $3/4$. -/
theorem volume_ergodicityCondition_sym_half :
    volume {q : Fin 3 → ℝ | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧
        ergodicityCondition ![q 0, q 1, q 1, q 2] (1 / 2)} = ENNReal.ofReal (3 / 4) :=
  (volume_ergodicityCondition_sym_eq_three_quarters_iff (by norm_num) (by norm_num)).mpr
    (by norm_num)

end ThreeDimensionalVolume

end

end Papers.arxiv_2101_01778
