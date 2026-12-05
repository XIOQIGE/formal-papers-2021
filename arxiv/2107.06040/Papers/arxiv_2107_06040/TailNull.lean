module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2107_06040.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tail Null Distribution of the Cauchy Combination Test for Fixed and Divergent Dimensions

Formalization of Conditions (D1) and (D2), Theorem 1, and Theorem 3 (named `theorem2_*` in Lean)
from `arXiv:2107.06040v4` (*The Cauchy Combination Test under Arbitrary Dependence Structures* by
Mingya Long, Zhengbang Li, Wei Zhang, and Qizhai Li):

1. Bivariate tail dependence condition `SatisfiesCondD1` for a fixed number `m` of $p$-values,
   together with `SatisfiesCondD1.of_lt` for symmetric pairs `i < j`.
2. `theorem1_cct_tail_fixed_m` (Theorem 1): when `p_i ~ U(0, 1)` for `i = 1, ..., m` and
   `SatisfiesCondD1 P ω p` holds, the Cauchy Combination Test statistic satisfies
   `lim_{t → ∞} P(CCT > t) / (0.5 - arctan(t) / π) = 1`.
3. Uniform bivariate tail dependence condition `SatisfiesCondD2` for divergent dimension `m = m(t)`
   with rate parameter `γ ∈ (0, 1]`, together with `SatisfiesCondD2.of_lt`.
4. `theorem2_cct_tail_divergent_m` and `theorem2_cct_tail_floor_rpow` (Theorem 3 in v4): when
   `p_{t,i} ~ U(0, 1)`, `m(t) = O(t^{γ/2})` (strengthening v4's `m(t) = o(t^{γ/2})`; in particular
   `m(t) = ⌊t^{γ/2}⌋₊`), and `SatisfiesCondD2 P γ m ω p` holds, the standard Cauchy upper-tail
   approximation continues to hold in high dimensions.

## Main declarations

- `Papers.arxiv_2107_06040.SatisfiesCondD1`,
  `Papers.arxiv_2107_06040.satisfiesCondD1_def`,
  `Papers.arxiv_2107_06040.satisfiesCondD1_iff`,
  `Papers.arxiv_2107_06040.SatisfiesCondD1.of_lt`
- `Papers.arxiv_2107_06040.theorem1_cct_tail_fixed_m`
- `Papers.arxiv_2107_06040.SatisfiesCondD2`,
  `Papers.arxiv_2107_06040.satisfiesCondD2_def`,
  `Papers.arxiv_2107_06040.satisfiesCondD2_iff`,
  `Papers.arxiv_2107_06040.SatisfiesCondD2.of_lt`
- `Papers.arxiv_2107_06040.theorem2_cct_tail_divergent_m`,
  `Papers.arxiv_2107_06040.theorem2_cct_tail_floor_rpow`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`):
  - Section 2.1, Condition (D1) (lines 192–196): `SatisfiesCondD1`, `SatisfiesCondD1.of_lt`.
  - Section 2.1, Theorem 1 (lines 199–201; proof in Supplementary Materials):
    `theorem1_cct_tail_fixed_m`.
  - Section 2.2, Condition (D2) (lines 250–259): `SatisfiesCondD2`, `SatisfiesCondD2.of_lt`.
  - Section 2.2, Theorem 3 (lines 262–265; Lean identifiers `theorem2_*`; proof in Supplementary
    Materials): `theorem2_cct_tail_divergent_m`, `theorem2_cct_tail_floor_rpow`.

## Formalization notes

- `TSA-MAIN-With-Details-With_supp.tex:192, 250`: Conditions (D1) and (D2) are printed only for
  ordered pairs `1 ≤ i < j ≤ m`, whereas the second lower-upper condition is asymmetric in `(i, j)`
  and the Supplementary Materials Bonferroni bounds require all `i ≠ j`. Counterexamples in
  `Papers/arxiv_2107_06040/TailNullBoundary.lean` show that Theorems 1 and 3 fail if only `i < j`
  is assumed.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics
open scoped ENNReal NNReal Topology

/-! ### 1. Bivariate Tail Condition (D1) for Fixed Dimension (`ArkivCCT.tex:116–124`) -/

/-- Bivariate extreme-tail dependence condition (D1) for fixed dimension `m`: there exists a
positive rate function `δ_t → 0` with `δ_t * t → ∞` as `t → ∞` such that for all `i ≠ j`,
both lower-lower and lower-upper joint tail probabilities decay at rate `o(1 / t)`. -/
def SatisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun t ↦ δ t * t) atTop atTop ∧
    ∀ ⦃i j : Fin m⦄, i ≠ j →
      (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
        0 < p j x ∧ p j x < (ω j / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ 1 / t) ∧
      (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / ((1 + δ t) * t)) ∧
        1 - (ω j / π) * (m / (δ t * t)) < p j x ∧ p j x < 1}) =o[atTop] (fun t : ℝ ↦ 1 / t)

/-- Definitional unfolding of `SatisfiesCondD1`. -/
theorem satisfiesCondD1_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) :
    SatisfiesCondD1 P ω p ↔
      ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j →
          (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
            0 < p j x ∧ p j x < (ω j / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ 1 / t) ∧
          (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / ((1 + δ t) * t)) ∧
            1 - (ω j / π) * (m / (δ t * t)) < p j x ∧ p j x < 1}) =o[atTop]
              (fun t : ℝ ↦ 1 / t) := Iff.rfl

/-- `simp`-normal equivalence characterization of `SatisfiesCondD1`. -/
@[simp]
theorem satisfiesCondD1_iff {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) :
    SatisfiesCondD1 P ω p ↔
      ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j →
          (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
            0 < p j x ∧ p j x < (ω j / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ t⁻¹) ∧
          (fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / ((1 + δ t) * t)) ∧
            1 - (ω j / π) * (m / (δ t * t)) < p j x ∧ p j x < 1}) =o[atTop]
              (fun t : ℝ ↦ t⁻¹) := by
  simp only [SatisfiesCondD1, one_div]

/-- Constructor for `SatisfiesCondD1` when both directions `(i, j)` and `(j, i)` are verified
for strictly ordered pairs `i < j`. -/
theorem SatisfiesCondD1.of_lt {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ} {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hlt : ∀ ⦃i j : Fin m⦄, i < j →
      ((fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
        0 < p j x ∧ p j x < (ω j / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ 1 / t)) ∧
      ((fun t : ℝ ↦ P.real {x | 0 < p j x ∧ p j x < (ω j / π) * (m / t) ∧
        0 < p i x ∧ p i x < (ω i / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ 1 / t)) ∧
      ((fun t : ℝ ↦ P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / ((1 + δ t) * t)) ∧
        1 - (ω j / π) * (m / (δ t * t)) < p j x ∧ p j x < 1}) =o[atTop] (fun t : ℝ ↦ 1 / t)) ∧
      ((fun t : ℝ ↦ P.real {x | 0 < p j x ∧ p j x < (ω j / π) * (m / ((1 + δ t) * t)) ∧
        1 - (ω i / π) * (m / (δ t * t)) < p i x ∧ p i x < 1}) =o[atTop] (fun t : ℝ ↦ 1 / t))) :
    SatisfiesCondD1 P ω p := by
  refine ⟨δ, hδ_pos, hδ_zero, hδt, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨h1, _, h3, _⟩ := hlt h
    exact ⟨h1, h3⟩
  · obtain ⟨_, h2, _, h4⟩ := hlt h
    exact ⟨h2, h4⟩

/-! ### 2. Measure, Bonferroni, and Quantile Conversion Helpers -/

private theorem nullMeasurableSet_gt_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    NullMeasurableSet {x | c < X x} P :=
  hX.nullMeasurable measurableSet_Ioi

private theorem aemeasurable_cctRandomVar {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ω : Fin m → ℝ) {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) :
    AEMeasurable (cctRandomVar ω p) P := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      AEMeasurable (fun x ↦ ω i * cauchyTransform (p i x)) P := fun i _ ↦
    aemeasurable_const.mul (measurable_cauchyTransform.comp_aemeasurable (hp i).aemeasurable)
  exact Finset.aemeasurable_fun_sum Finset.univ hterm

private theorem measureReal_gt_le_eq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {a b : ℝ} (hab : a ≤ b) :
    P.real {x | a < X x ∧ X x ≤ b} = P.real {x | a < X x} - P.real {x | b < X x} := by
  have hunion : {x | a < X x} = {x | a < X x ∧ X x ≤ b} ∪ {x | b < X x} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro hax
      by_cases hbx : b < X x
      · exact Or.inr hbx
      · exact Or.inl ⟨hax, not_lt.mp hbx⟩
    · rintro (⟨hax, _⟩ | hbx)
      · exact hax
      · exact hab.trans_lt hbx
  have hdisj : Disjoint {x | a < X x ∧ X x ≤ b} {x | b < X x} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2
  have hnull : NullMeasurableSet {x | b < X x} P := nullMeasurableSet_gt_of_aemeasurable hX b
  have hadd := measureReal_union_add_inter₀ (μ := P) hnull
    (s := {x | a < X x ∧ X x ≤ b}) (t := {x | b < X x})
  rw [← hunion, hdisj.inter_eq, measureReal_empty, add_zero] at hadd
  linarith

private theorem bonferroni_finset {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) P) :
    (∑ i ∈ s, P.real (A i) - ∑ i ∈ s, ∑ j ∈ s.erase i, P.real (A i ∩ A j) ≤
      P.real (⋃ i ∈ s, A i)) ∧
    (P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hAs : ∀ i ∈ s, NullMeasurableSet (A i) P := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_lo, ih_hi⟩ := ih hAs
    have ha_null : NullMeasurableSet (A a) P := hA a (Finset.mem_insert_self a s)
    set U : Set Ω := ⋃ i ∈ s, A i
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ U := by
      ext x
      simp [U]
    have hadd := measureReal_union_add_inter₀' (μ := P) ha_null (s := A a) (t := U)
      (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _)
    have hinter_eq : A a ∩ U = ⋃ j ∈ s, (A a ∩ A j) := by
      ext x
      simp [U]
    have hinter_le : P.real (A a ∩ U) ≤ ∑ j ∈ s, P.real (A a ∩ A j) := by
      rw [hinter_eq]
      exact (measureReal_mono (h₂ := measure_ne_top P _) Subset.rfl).trans
        (measureReal_biUnion_finset_le s (fun j ↦ A a ∩ A j))
    have hsum_single : ∑ i ∈ insert a s, P.real (A i) = P.real (A a) + ∑ i ∈ s, P.real (A i) :=
      Finset.sum_insert ha
    have hsum_double_ge :
        (∑ j ∈ s, P.real (A a ∩ A j)) + ∑ i ∈ s, ∑ j ∈ s.erase i, P.real (A i ∩ A j) ≤
          ∑ i ∈ insert a s, ∑ j ∈ (insert a s).erase i, P.real (A i ∩ A j) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      refine add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _
      have h_erase : (insert a s).erase i = insert a (s.erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hji, rfl | hjs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hji, hjs⟩
        · rintro (rfl | ⟨hji, hjs⟩)
          · exact ⟨fun h ↦ ha (h ▸ hi), Or.inl rfl⟩
          · exact ⟨hji, Or.inr hjs⟩
      have ha_not_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [h_erase, Finset.sum_insert ha_not_erase]
      exact le_add_of_nonneg_left measureReal_nonneg
    rw [hunion, hsum_single]
    refine ⟨?_, ?_⟩
    · linarith
    · have hnonneg : 0 ≤ P.real (A a ∩ U) := measureReal_nonneg
      linarith

private theorem ae_forall_mem_Ioo_of_hasLaw {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) :
    ∀ᵐ x ∂P, ∀ i : Fin m, p i x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hpi := hp i
  rw [ae_iff]
  have hpre : {x | ¬ p i x ∈ Ioo (0 : ℝ) 1} = p i ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable measurableSet_Ioo.compl,
    hpi.map_eq]
  have hae := ae_mem_Ioo_unitUniformMeasure
  rw [ae_iff] at hae
  exact hae

private theorem mem_Ioo_p_of_weighted_cauchyTransform_gt {w c u : ℝ}
    (hw : 0 ≤ w) (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hgt : c < w * cauchyTransform u) :
    0 < w ∧ 0 < u ∧ u < (w / π) * (1 / c) := by
  have hw_pos : 0 < w := by
    rcases hw.eq_or_lt with rfl | hpos
    · simp at hgt
      linarith
    · exact hpos
  have hc_div : c / w < cauchyTransform u := (div_lt_iff₀' hw_pos).mpr hgt
  have hp_lt : u < stdCauchyTail (c / w) := by
    rw [stdCauchyTail_def]
    exact (cauchyTransform_gt_iff_of_mem_Ioo hu).mp hc_div
  have hcw_pos : 0 < c / w := div_pos hc hw_pos
  have htail_lt : stdCauchyTail (c / w) < (w / π) * (1 / c) := by
    have h1 := stdCauchyTail_lt_inv_pi_mul hcw_pos
    have h2 : 1 / (π * (c / w)) = (w / π) * (1 / c) := by
      field_simp [pi_ne_zero, hw_pos.ne', hc.ne']
    rwa [h2] at h1
  exact ⟨hw_pos, hu.1, hp_lt.trans htail_lt⟩

private theorem mem_Ioo_p_of_weighted_cauchyTransform_le_neg {w c u : ℝ}
    (hw : 0 ≤ w) (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hle : w * cauchyTransform u ≤ -c) :
    0 < w ∧ 1 - (w / π) * (1 / c) < u ∧ u < 1 := by
  have hw_pos : 0 < w := by
    rcases hw.eq_or_lt with rfl | hpos
    · simp at hle
      linarith
    · exact hpos
  have hc_div : cauchyTransform u ≤ -(c / w) := by
    rw [← neg_div]
    exact (le_div_iff₀' hw_pos).mpr hle
  have hp_ge : 1 / 2 - Real.arctan (-(c / w)) / π ≤ u :=
    (cauchyTransform_le_iff_of_mem_Ioo hu).mp hc_div
  have h_eq : 1 / 2 - Real.arctan (-(c / w)) / π = 1 - stdCauchyTail (c / w) := by
    rw [Real.arctan_neg, stdCauchyTail_def]
    ring
  have hcw_pos : 0 < c / w := div_pos hc hw_pos
  have htail_lt : stdCauchyTail (c / w) < (w / π) * (1 / c) := by
    have h1 := stdCauchyTail_lt_inv_pi_mul hcw_pos
    have h2 : 1 / (π * (c / w)) = (w / π) * (1 / c) := by
      field_simp [pi_ne_zero, hw_pos.ne', hc.ne']
    rwa [h2] at h1
  exact ⟨hw_pos, by linarith, hu.2⟩

/-! ### 3. Pointwise Decomposition and Event Bounds for `CCT > t` -/

private def eventA {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ)
    (δ t : ℝ) (i : Fin m) : Set Ω :=
  {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ t < cctRandomVar ω p x}

private def eventB {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ)
    (δ t : ℝ) (i : Fin m) : Set Ω :=
  {x | ω i * cauchyTransform (p i x) ≤ (1 + δ) * t ∧ t < cctRandomVar ω p x}

private def unionEventA {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ)
    (δ t : ℝ) : Set Ω :=
  ⋃ i : Fin m, eventA ω p δ t i

private def interEventB {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ)
    (δ t : ℝ) : Set Ω :=
  ⋂ i : Fin m, eventB ω p δ t i

private def tailJ1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i : Fin m) : ℝ :=
  P.real {x | (1 + δ) * t < ω i * cauchyTransform (p i x)}

private def tailJ2 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i : Fin m) : ℝ :=
  P.real {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ cctRandomVar ω p x ≤ t}

private def bandI2 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i : Fin m) : ℝ :=
  P.real {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
    ω i * cauchyTransform (p i x) ≤ (1 + δ) * t}

private def pairI1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i j : Fin m) : ℝ :=
  P.real {x | t / m < ω i * cauchyTransform (p i x) ∧
    ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
    δ * t / ((m : ℝ) - 1) < ω j * cauchyTransform (p j x)}

private def pairJ2 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i j : Fin m) : ℝ :=
  P.real {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧
    ω j * cauchyTransform (p j x) ≤ -(δ * t) / ((m : ℝ) - 1)}

private def condD1Event1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i j : Fin m) : ℝ :=
  P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
    0 < p j x ∧ p j x < (ω j / π) * (m / (δ * t))}

private def condD1Event2 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (i j : Fin m) : ℝ :=
  P.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / ((1 + δ) * t)) ∧
    1 - (ω j / π) * (m / (δ * t)) < p j x ∧ p j x < 1}

private theorem cct_gt_eq_unionEventA_union_interEventB {m : ℕ} {Ω : Type*} (hm : 0 < m)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) :
    {x | t < cctRandomVar ω p x} = unionEventA ω p δ t ∪ interEventB ω p δ t := by
  ext x
  simp only [mem_ofPred_eq, mem_union, unionEventA, interEventB, eventA, eventB, mem_iUnion,
    mem_iInter]
  constructor
  · intro hcct
    by_cases hex : ∃ i : Fin m, (1 + δ) * t < ω i * cauchyTransform (p i x)
    · obtain ⟨i, hi⟩ := hex
      exact Or.inl ⟨i, hi, hcct⟩
    · push Not at hex
      exact Or.inr fun i ↦ ⟨hex i, hcct⟩
  · rintro (⟨_, _, hcct⟩ | h)
    · exact hcct
    · exact (h ⟨0, hm⟩).2

private theorem disjoint_unionEventA_interEventB {m : ℕ} {Ω : Type*}
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) :
    Disjoint (unionEventA ω p δ t) (interEventB ω p δ t) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  simp only [unionEventA, eventA, mem_iUnion, mem_ofPred_eq] at hxA
  simp only [interEventB, eventB, mem_iInter, mem_ofPred_eq] at hxB
  obtain ⟨i, hi, _⟩ := hxA
  exact not_lt_of_ge (hxB i).1 hi

private theorem nullMeasurableSet_eventA {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) (δ t : ℝ) (i : Fin m) :
    NullMeasurableSet (eventA ω p δ t i) P := by
  have h1 : AEMeasurable (fun x ↦ ω i * cauchyTransform (p i x)) P :=
    aemeasurable_const.mul (measurable_cauchyTransform.comp_aemeasurable (hp i).aemeasurable)
  have h2 : AEMeasurable (cctRandomVar ω p) P := aemeasurable_cctRandomVar ω hp
  exact (nullMeasurableSet_gt_of_aemeasurable h1 _).inter
    (nullMeasurableSet_gt_of_aemeasurable h2 _)

private theorem nullMeasurableSet_unionEventA {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) (δ t : ℝ) :
    NullMeasurableSet (unionEventA ω p δ t) P :=
  NullMeasurableSet.iUnion (nullMeasurableSet_eventA hp δ t)

private theorem measureReal_cct_gt_eq_add {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : 0 < m)
    {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) (δ t : ℝ) :
    P.real {x | t < cctRandomVar ω p x} =
      P.real (unionEventA ω p δ t) + P.real (interEventB ω p δ t) := by
  rw [cct_gt_eq_unionEventA_union_interEventB hm ω p δ t]
  have hadd := measureReal_union_add_inter₀' (μ := P) (nullMeasurableSet_unionEventA hp δ t)
    (s := unionEventA ω p δ t) (t := interEventB ω p δ t)
  rw [(disjoint_unionEventA_interEventB ω p δ t).inter_eq, measureReal_empty, add_zero] at hadd
  exact hadd

private theorem measureReal_interEventB_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : 0 < m)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (hδt : 0 < δ * t) :
    P.real (interEventB ω p δ t) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, pairI1 P ω p δ t i j) +
        ∑ i : Fin m, bandI2 P ω p δ t i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : interEventB ω p δ t ⊆
      ⋃ i : Fin m, ({x | t / m < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
        t < cctRandomVar ω p x} ∪
      {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 + δ) * t}) := by
    intro x hx
    simp only [interEventB, eventB, mem_iInter, mem_ofPred_eq] at hx
    have hcct : t < cctRandomVar ω p x := (hx ⟨0, hm⟩).2
    have hex_i : ∃ i : Fin m, t / m < ω i * cauchyTransform (p i x) := by
      by_contra hno
      push Not at hno
      have hsum : cctRandomVar ω p x ≤ t := by
        calc cctRandomVar ω p x = ∑ i : Fin m, ω i * cauchyTransform (p i x) := rfl
          _ ≤ ∑ _ : Fin m, t / (m : ℝ) := Finset.sum_le_sum fun i _ ↦ hno i
          _ = (m : ℝ) * (t / (m : ℝ)) := by simp
          _ = t := mul_div_cancel₀ t hm_pos.ne'
      linarith
    obtain ⟨i, hi_gt⟩ := hex_i
    simp only [mem_iUnion, mem_union, mem_ofPred_eq]
    refine ⟨i, ?_⟩
    by_cases hle : ω i * cauchyTransform (p i x) ≤ (1 - δ) * t
    · exact Or.inl ⟨hi_gt, hle, hcct⟩
    · exact Or.inr ⟨not_le.mp hle, (hx i).1⟩
  have h1 : P.real (interEventB ω p δ t) ≤
      ∑ i : Fin m, P.real ({x | t / m < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
        t < cctRandomVar ω p x} ∪
      {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 + δ) * t}) :=
    (measureReal_mono (h₂ := measure_ne_top P _) hsub).trans (measureReal_iUnion_fintype_le _)
  have h2 : ∀ i : Fin m,
      P.real ({x | t / m < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
        t < cctRandomVar ω p x} ∪
      {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 + δ) * t}) ≤
      (∑ j ∈ Finset.univ.erase i, pairI1 P ω p δ t i j) + bandI2 P ω p δ t i := by
    intro i
    refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
    have hsub_i : {x | t / m < ω i * cauchyTransform (p i x) ∧
        ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
        t < cctRandomVar ω p x} ⊆
        ⋃ j ∈ Finset.univ.erase i, {x | t / m < ω i * cauchyTransform (p i x) ∧
          ω i * cauchyTransform (p i x) ≤ (1 - δ) * t ∧
          δ * t / ((m : ℝ) - 1) < ω j * cauchyTransform (p j x)} := by
      intro x ⟨hi1, hi2, hcct⟩
      have hrest : δ * t < ∑ j ∈ Finset.univ.erase i, ω j * cauchyTransform (p j x) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j ↦ ω j * cauchyTransform (p j x)) (Finset.mem_univ i)
        change ω i * cauchyTransform (p i x) +
          ∑ j ∈ Finset.univ.erase i, ω j * cauchyTransform (p j x) = cctRandomVar ω p x at hsplit
        linarith
      have hne_erase : (Finset.univ.erase i).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hrest
        linarith
      have hm_ge2 : (0 : ℝ) < (m : ℝ) - 1 := by
        have hcard := Finset.card_pos.mpr hne_erase
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          at hcard
        have : (1 : ℝ) < m := Nat.one_lt_cast.mpr (by omega)
        linarith
      have hex_j : ∃ j ∈ Finset.univ.erase i,
          δ * t / ((m : ℝ) - 1) < ω j * cauchyTransform (p j x) := by
        by_contra hno
        push Not at hno
        have hsum_le := Finset.sum_le_sum hno
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hm, Nat.cast_one, mul_div_cancel₀ _ hm_ge2.ne'] at hsum_le
        linarith
      obtain ⟨j, hj, hj_gt⟩ := hex_j
      exact mem_iUnion₂.mpr ⟨j, hj, hi1, hi2, hj_gt⟩
    exact (measureReal_mono (h₂ := measure_ne_top P _) hsub_i).trans
      (measureReal_biUnion_finset_le (Finset.univ.erase i) _)
  calc P.real (interEventB ω p δ t)
      ≤ ∑ i : Fin m, ((∑ j ∈ Finset.univ.erase i, pairI1 P ω p δ t i j) +
          bandI2 P ω p δ t i) := h1.trans (Finset.sum_le_sum fun i _ ↦ h2 i)
    _ = (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, pairI1 P ω p δ t i j) +
          ∑ i : Fin m, bandI2 P ω p δ t i := Finset.sum_add_distrib

private theorem measureReal_eventA_eq_sub {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) (δ t : ℝ) (i : Fin m) :
    P.real (eventA ω p δ t i) = tailJ1 P ω p δ t i - tailJ2 P ω p δ t i := by
  have hunion : {x | (1 + δ) * t < ω i * cauchyTransform (p i x)} =
      eventA ω p δ t i ∪
        {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ cctRandomVar ω p x ≤ t} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, eventA]
    constructor
    · intro h
      by_cases hcct : t < cctRandomVar ω p x
      · exact Or.inl ⟨h, hcct⟩
      · exact Or.inr ⟨h, not_lt.mp hcct⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (eventA ω p δ t i)
      {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ cctRandomVar ω p x ≤ t} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx2.2 hx1.2
  have hadd := measureReal_union_add_inter₀' (μ := P) (nullMeasurableSet_eventA hp δ t i)
    (s := eventA ω p δ t i)
    (t := {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ cctRandomVar ω p x ≤ t})
  rw [← hunion, hdisj.inter_eq, measureReal_empty, add_zero] at hadd
  change tailJ1 P ω p δ t i = P.real (eventA ω p δ t i) + tailJ2 P ω p δ t i at hadd
  linarith

private theorem tailJ2_le_sum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : 0 < m)
    (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (δ t : ℝ) (hδt : 0 < δ * t) (i : Fin m) :
    tailJ2 P ω p δ t i ≤ ∑ j ∈ Finset.univ.erase i, pairJ2 P ω p δ t i j := by
  have hsub : {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧ cctRandomVar ω p x ≤ t} ⊆
      ⋃ j ∈ Finset.univ.erase i, {x | (1 + δ) * t < ω i * cauchyTransform (p i x) ∧
        ω j * cauchyTransform (p j x) ≤ -(δ * t) / ((m : ℝ) - 1)} := by
    intro x ⟨hi_gt, hcct⟩
    have hrest : ∑ j ∈ Finset.univ.erase i, ω j * cauchyTransform (p j x) < -(δ * t) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j ↦ ω j * cauchyTransform (p j x)) (Finset.mem_univ i)
      change ω i * cauchyTransform (p i x) +
        ∑ j ∈ Finset.univ.erase i, ω j * cauchyTransform (p j x) = cctRandomVar ω p x at hsplit
      linarith
    have hne_erase : (Finset.univ.erase i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hrest
      linarith
    have hm_ge2 : (0 : ℝ) < (m : ℝ) - 1 := by
      have hcard := Finset.card_pos.mpr hne_erase
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        at hcard
      have : (1 : ℝ) < m := Nat.one_lt_cast.mpr (by omega)
      linarith
    have hex_j : ∃ j ∈ Finset.univ.erase i,
        ω j * cauchyTransform (p j x) ≤ -(δ * t) / ((m : ℝ) - 1) := by
      by_contra hno
      push Not at hno
      have hsum_gt : ∑ j ∈ Finset.univ.erase i, -(δ * t) / ((m : ℝ) - 1) <
          ∑ j ∈ Finset.univ.erase i, ω j * cauchyTransform (p j x) :=
        Finset.sum_lt_sum_of_nonempty hne_erase fun j hj ↦ hno j hj
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hm, Nat.cast_one, mul_div_cancel₀ _ hm_ge2.ne'] at hsum_gt
      linarith
    obtain ⟨j, hj, hj_le⟩ := hex_j
    exact mem_iUnion₂.mpr ⟨j, hj, hi_gt, hj_le⟩
  exact (measureReal_mono (h₂ := measure_ne_top P _) hsub).trans
    (measureReal_biUnion_finset_le (Finset.univ.erase i) _)

private theorem two_le_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) : 2 ≤ m := by
  have hcard : 2 ≤ Fintype.card (Fin m) :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
  simpa using hcard

private theorem measureReal_le_of_inter_forall_mem_Ioo_subset {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) {S T : Set Ω}
    (hsub : S ∩ {x | ∀ k : Fin m, p k x ∈ Ioo (0 : ℝ) 1} ⊆ T) :
    P.real S ≤ P.real T := by
  have hae_eq : P.real S = P.real (S ∩ {x | ∀ k : Fin m, p k x ∈ Ioo (0 : ℝ) 1}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_forall_mem_Ioo_of_hasLaw hp] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  rw [hae_eq]
  exact measureReal_mono hsub

private theorem pairI1_le_condD1Event1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hω : IsCctWeights ω) (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    {δ t : ℝ} (ht : 0 < t) (hδ : 0 < δ) (_hδ1 : δ < 1) {i j : Fin m} (hij : i ≠ j) :
    pairI1 P ω p δ t i j ≤ condD1Event1 P ω p δ t i j := by
  have hm_ge2 : 2 ≤ m := two_le_of_ne hij
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr (by omega)
    linarith
  refine measureReal_le_of_inter_forall_mem_Ioo_subset hp ?_
  rintro x ⟨⟨hi_gt, _, hj_gt⟩, hIoo⟩
  obtain ⟨_, hpi0, hpi_lt⟩ := mem_Ioo_p_of_weighted_cauchyTransform_gt (hω.1 i)
    (div_pos ht hm_pos) (hIoo i) hi_gt
  obtain ⟨hwj_pos, hpj0, hpj_lt⟩ := mem_Ioo_p_of_weighted_cauchyTransform_gt (hω.1 j)
    (div_pos (mul_pos hδ ht) hm1_pos) (hIoo j) hj_gt
  have hi_eq : (ω i / π) * (1 / (t / (m : ℝ))) = (ω i / π) * (m / t) := by
    field_simp [pi_ne_zero, ht.ne', hm_pos.ne']
  have hj_bound : (ω j / π) * (1 / (δ * t / ((m : ℝ) - 1))) <
      (ω j / π) * (m / (δ * t)) := by
    have h_eq : (ω j / π) * (1 / (δ * t / ((m : ℝ) - 1))) =
        (ω j / π) * (((m : ℝ) - 1) / (δ * t)) := by
      field_simp [pi_ne_zero, hδ.ne', ht.ne', hm1_pos.ne']
    rw [h_eq]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (sub_one_lt _) (mul_pos hδ ht)) (div_pos hwj_pos pi_pos)
  exact ⟨hpi0, hi_eq ▸ hpi_lt, hpj0, hpj_lt.trans hj_bound⟩

private theorem inter_eventA_le_condD1Event1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hω : IsCctWeights ω) (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    {δ t : ℝ} (ht : 0 < t) (hδ : 0 < δ) {i j : Fin m} (hij : i ≠ j) :
    P.real (eventA ω p δ t i ∩ eventA ω p δ t j) ≤ condD1Event1 P ω p δ t i j := by
  have hm_ge2 : 2 ≤ m := two_le_of_ne hij
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have h1δ_pos : 0 < 1 + δ := by linarith
  refine measureReal_le_of_inter_forall_mem_Ioo_subset hp ?_
  rintro x ⟨⟨⟨hi_gt, _⟩, ⟨hj_gt, _⟩⟩, hIoo⟩
  obtain ⟨hwi_pos, hpi0, hpi_lt⟩ := mem_Ioo_p_of_weighted_cauchyTransform_gt (hω.1 i)
    (mul_pos h1δ_pos ht) (hIoo i) hi_gt
  obtain ⟨hwj_pos, hpj0, hpj_lt⟩ := mem_Ioo_p_of_weighted_cauchyTransform_gt (hω.1 j)
    (mul_pos h1δ_pos ht) (hIoo j) hj_gt
  have hi_bound : (ω i / π) * (1 / ((1 + δ) * t)) ≤ (ω i / π) * (m / t) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hω.1 i) pi_pos.le)
    exact div_le_div₀ (by positivity) hm_ge1 ht (by nlinarith)
  have hj_bound : (ω j / π) * (1 / ((1 + δ) * t)) ≤ (ω j / π) * (m / (δ * t)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hω.1 j) pi_pos.le)
    exact div_le_div₀ (by positivity) hm_ge1 (mul_pos hδ ht) (by nlinarith)
  exact ⟨hpi0, hpi_lt.trans_le hi_bound, hpj0, hpj_lt.trans_le hj_bound⟩

private theorem pairJ2_le_condD1Event2 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hω : IsCctWeights ω) (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    {δ t : ℝ} (ht : 0 < t) (hδ : 0 < δ) {i j : Fin m} (hij : i ≠ j) :
    pairJ2 P ω p δ t i j ≤ condD1Event2 P ω p δ t i j := by
  have hm_ge2 : 2 ≤ m := two_le_of_ne hij
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr (by omega)
    linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  refine measureReal_le_of_inter_forall_mem_Ioo_subset hp ?_
  rintro x ⟨⟨hi_gt, hj_le⟩, hIoo⟩
  obtain ⟨_, hpi0, hpi_lt⟩ := mem_Ioo_p_of_weighted_cauchyTransform_gt (hω.1 i)
    (mul_pos h1δ_pos ht) (hIoo i) hi_gt
  have hj_le' : ω j * cauchyTransform (p j x) ≤ -(δ * t / ((m : ℝ) - 1)) := by
    rwa [neg_div] at hj_le
  obtain ⟨hwj_pos, hpj_gt, hpj1⟩ := mem_Ioo_p_of_weighted_cauchyTransform_le_neg (hω.1 j)
    (div_pos (mul_pos hδ ht) hm1_pos) (hIoo j) hj_le'
  have hi_bound : (ω i / π) * (1 / ((1 + δ) * t)) ≤ (ω i / π) * (m / ((1 + δ) * t)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hω.1 i) pi_pos.le)
    exact div_le_div_of_nonneg_right hm_ge1 (by positivity)
  have hj_bound : (ω j / π) * (1 / (δ * t / ((m : ℝ) - 1))) <
      (ω j / π) * (m / (δ * t)) := by
    have h_eq : (ω j / π) * (1 / (δ * t / ((m : ℝ) - 1))) =
        (ω j / π) * (((m : ℝ) - 1) / (δ * t)) := by
      field_simp [pi_ne_zero, hδ.ne', ht.ne', hm1_pos.ne']
    rw [h_eq]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (sub_one_lt _) (mul_pos hδ ht)) (div_pos hwj_pos pi_pos)
  exact ⟨hpi0, hpi_lt.trans_le hi_bound, by linarith, hpj1⟩

/-! ### 4. Uniform Single-Coordinate Cauchy Tail Asymptotics -/

private theorem sum_cube_le_one_of_isCctWeights {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω) :
    ∑ i : Fin m, (ω i) ^ 3 ≤ 1 := by
  calc ∑ i : Fin m, (ω i) ^ 3
      ≤ ∑ i : Fin m, ω i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 := hω.1 i
        have h1 := hω.le_one i
        nlinarith [sq_nonneg (ω i)]
    _ = 1 := hω.2

private theorem tailJ1_eq_of_pos {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    {δ t : ℝ} {i : Fin m} (hwi : 0 < ω i) :
    tailJ1 P ω p δ t i = stdCauchyTail ((1 + δ) * t / ω i) := by
  have heq : {x | (1 + δ) * t < ω i * cauchyTransform (p i x)} =
      {x | (1 + δ) * t / ω i < cauchyTransform (p i x)} := by
    ext x
    simp only [mem_ofPred_eq, div_lt_iff₀' hwi]
  rw [tailJ1, heq, measureReal_cauchyTransform_Ioi_of_unitUniformMeasure (hp i)]

private theorem tailJ1_eq_zero_of_eq_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} (p : Fin m → Ω → ℝ)
    {δ t : ℝ} (ht : 0 < t) (hδ : 0 < δ) {i : Fin m} (hwi : ω i = 0) :
    tailJ1 P ω p δ t i = 0 := by
  have hempty : {x | (1 + δ) * t < ω i * cauchyTransform (p i x)} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, hwi, zero_mul, mem_empty_iff_false, iff_false, not_lt]
    positivity
  rw [tailJ1, hempty, measureReal_empty]

private theorem bandI2_eq_of_pos {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hp : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    {δ t : ℝ} (ht : 0 < t) (hδ : 0 < δ) {i : Fin m} (hwi : 0 < ω i) :
    bandI2 P ω p δ t i =
      stdCauchyTail ((1 - δ) * t / ω i) - stdCauchyTail ((1 + δ) * t / ω i) := by
  have heq : {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
      ω i * cauchyTransform (p i x) ≤ (1 + δ) * t} =
      {x | (1 - δ) * t / ω i < cauchyTransform (p i x) ∧
        cauchyTransform (p i x) ≤ (1 + δ) * t / ω i} := by
    ext x
    simp only [mem_ofPred_eq, div_lt_iff₀' hwi, le_div_iff₀' hwi]
  have hX : AEMeasurable (fun x ↦ cauchyTransform (p i x)) P :=
    measurable_cauchyTransform.comp_aemeasurable (hp i).aemeasurable
  have hab : (1 - δ) * t / ω i ≤ (1 + δ) * t / ω i := by
    gcongr
    linarith
  rw [bandI2, heq, measureReal_gt_le_eq_sub hX hab,
    measureReal_cauchyTransform_Ioi_of_unitUniformMeasure (hp i),
    measureReal_cauchyTransform_Ioi_of_unitUniformMeasure (hp i)]

private theorem bandI2_eq_zero_of_eq_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} (p : Fin m → Ω → ℝ)
    {δ t : ℝ} (ht : 0 < t) (hδ1 : δ < 1) {i : Fin m} (hwi : ω i = 0) :
    bandI2 P ω p δ t i = 0 := by
  have hempty : {x | (1 - δ) * t < ω i * cauchyTransform (p i x) ∧
      ω i * cauchyTransform (p i x) ≤ (1 + δ) * t} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, hwi, zero_mul, mem_empty_iff_false, iff_false, not_and]
    intro hlt
    exfalso
    have : 0 < (1 - δ) * t := mul_pos (sub_pos.mpr hδ1) ht
    linarith
  rw [bandI2, hempty, measureReal_empty]

private theorem sum_bandI2_isLittleO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hp : ∀ᶠ t in atTop, ∀ i : Fin (m t), HasLaw (p t i) unitUniformMeasure P) :
    (fun t : ℝ ↦ ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i) =o[atTop]
      (fun t : ℝ ↦ 1 / t) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hδ_half : ∀ᶠ t in atTop, δ t < 1 / 2 :=
      hδ_zero.eventually (Iio_mem_nhds (by norm_num))
    have hlim : Tendsto (fun t : ℝ ↦
        (2 / π) * (δ t / ((1 - δ t) * (1 + δ t))) + 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 2))
        atTop (𝓝 ((2 / π) * (0 / ((1 - 0) * (1 + 0))) + 0)) := by
      refine Tendsto.add ?_ ?_
      · refine (hδ_zero.div ?_ (by norm_num)).const_mul (2 / π)
        exact (tendsto_const_nhds.sub hδ_zero).mul (tendsto_const_nhds.add hδ_zero)
      · have hden : Tendsto (fun t : ℝ ↦ 3 * π * (1 + δ t) ^ 3 * t ^ 2) atTop atTop := by
          have h1 : Tendsto (fun t : ℝ ↦ 3 * π * (1 + δ t) ^ 3) atTop
              (𝓝 (3 * π * (1 + 0) ^ 3)) :=
            ((tendsto_const_nhds.add hδ_zero).pow 3).const_mul (3 * π)
          have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num)
          exact h1.pos_mul_atTop (by positivity) h2
        exact tendsto_const_nhds.div_atTop hden
    rw [zero_div, mul_zero, zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hnonneg : 0 ≤ ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      exact div_nonneg hnonneg (one_div_nonneg.mpr ht.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hδ_half, hω, hp] with
        t ht hδt hδt_half hωt hpt
      have hterm : ∀ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i ≤
          (ω t i / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
            (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
        intro i
        rcases (hωt.1 i).eq_or_lt with hwi0 | hwi_pos
        · rw [bandI2_eq_zero_of_eq_zero (p t) ht (by linarith) hwi0.symm, ← hwi0]
          simp
        · rw [bandI2_eq_of_pos hpt ht hδt hwi_pos]
          have hu1 : 0 < (1 - δ t) * t / ω t i := by
            have : 0 < 1 - δ t := by linarith
            positivity
          have hu2 : 0 < (1 + δ t) * t / ω t i := by positivity
          have hup := (stdCauchyTail_lt_inv_pi_mul hu1).le
          have hlo := inv_pi_mul_sub_le_stdCauchyTail hu2
          have h1 : 1 / (π * ((1 - δ t) * t / ω t i)) - 1 / (π * ((1 + δ t) * t / ω t i)) =
              (ω t i / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) := by
            have h1m : 1 - δ t ≠ 0 := by linarith
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', hwi_pos.ne', h1m, h1p]
            ring
          have h2 : 1 / (3 * π * ((1 + δ t) * t / ω t i) ^ 3) =
              (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', hwi_pos.ne', h1p]
          linarith
      have hsum : ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i ≤
          (1 / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
            1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
        calc ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i
            ≤ ∑ i : Fin (m t), ((ω t i / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
                (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin (m t), ω t i) / (π * t) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
                (∑ i : Fin (m t), (ω t i) ^ 3) / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]
          _ ≤ (1 / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
                1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
              rw [hωt.2]
              gcongr
              exact sum_cube_le_one_of_isCctWeights hωt
      rw [div_div_eq_mul_div, div_one]
      calc (∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i) * t
          ≤ ((1 / (π * t)) * (2 * δ t / ((1 - δ t) * (1 + δ t))) +
              1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3)) * t :=
            mul_le_mul_of_nonneg_right hsum ht.le
        _ = (2 / π) * (δ t / ((1 - δ t) * (1 + δ t))) +
              1 / (3 * π * (1 + δ t) ^ 3 * t ^ 2) := by
            have h1m : 1 - δ t ≠ 0 := by linarith
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', h1m, h1p]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    exact False.elim ((one_div_pos.mpr ht).ne' h0)

private theorem sum_tailJ1_sub_isLittleO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hp : ∀ᶠ t in atTop, ∀ i : Fin (m t), HasLaw (p t i) unitUniformMeasure P) :
    (fun t : ℝ ↦ (∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) =o[atTop]
      (fun t : ℝ ↦ 1 / t) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun t : ℝ ↦
        -(δ t / (π * (1 + δ t)) + 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 2)))
        atTop (𝓝 (-(0 / (π * (1 + 0)) + 0))) := by
      refine Tendsto.neg (Tendsto.add ?_ ?_)
      · exact hδ_zero.div ((tendsto_const_nhds.add hδ_zero).const_mul π) (by positivity)
      · have hden : Tendsto (fun t : ℝ ↦ 3 * π * (1 + δ t) ^ 3 * t ^ 2) atTop atTop := by
          have h1 : Tendsto (fun t : ℝ ↦ 3 * π * (1 + δ t) ^ 3) atTop
              (𝓝 (3 * π * (1 + 0) ^ 3)) :=
            ((tendsto_const_nhds.add hδ_zero).pow 3).const_mul (3 * π)
          have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num)
          exact h1.pos_mul_atTop (by positivity) h2
        exact tendsto_const_nhds.div_atTop hden
    rw [zero_div, zero_add, neg_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hω, hp] with t ht hδt hωt hpt
      have hterm_lo : ∀ i : Fin (m t),
          ω t i / (π * (1 + δ t) * t) - (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) ≤
            tailJ1 P (ω t) (p t) (δ t) t i := by
        intro i
        rcases (hωt.1 i).eq_or_lt with hwi0 | hwi_pos
        · rw [tailJ1_eq_zero_of_eq_zero (p t) ht hδt hwi0.symm, ← hwi0]
          simp
        · rw [tailJ1_eq_of_pos hpt hwi_pos]
          have hu : 0 < (1 + δ t) * t / ω t i := by positivity
          have hlo := inv_pi_mul_sub_le_stdCauchyTail hu
          have h1 : 1 / (π * ((1 + δ t) * t / ω t i)) = ω t i / (π * (1 + δ t) * t) := by
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', hwi_pos.ne', h1p]
          have h2 : 1 / (3 * π * ((1 + δ t) * t / ω t i) ^ 3) =
              (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', hwi_pos.ne', h1p]
          linarith
      have hsum_lo : 1 / (π * (1 + δ t) * t) - 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3) ≤
          ∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i := by
        calc 1 / (π * (1 + δ t) * t) - 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3)
            ≤ (∑ i : Fin (m t), ω t i) / (π * (1 + δ t) * t) -
                (∑ i : Fin (m t), (ω t i) ^ 3) / (3 * π * (1 + δ t) ^ 3 * t ^ 3) := by
              rw [hωt.2]
              gcongr
              exact sum_cube_le_one_of_isCctWeights hωt
          _ = ∑ i : Fin (m t),
                (ω t i / (π * (1 + δ t) * t) - (ω t i) ^ 3 / (3 * π * (1 + δ t) ^ 3 * t ^ 3)) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
          _ ≤ ∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i :=
              Finset.sum_le_sum fun i _ ↦ hterm_lo i
      rw [div_div_eq_mul_div, div_one]
      have hdiff : -(δ t / (π * (1 + δ t)) + 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 2)) =
          ((1 / (π * (1 + δ t) * t) - 1 / (3 * π * (1 + δ t) ^ 3 * t ^ 3)) - 1 / (π * t)) * t := by
        have h1p : 1 + δ t ≠ 0 := by linarith
        field_simp [pi_ne_zero, ht.ne', h1p]
        ring
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hω, hp] with t ht hδt hωt hpt
      have hterm_hi : ∀ i : Fin (m t),
          tailJ1 P (ω t) (p t) (δ t) t i ≤ ω t i / (π * (1 + δ t) * t) := by
        intro i
        rcases (hωt.1 i).eq_or_lt with hwi0 | hwi_pos
        · rw [tailJ1_eq_zero_of_eq_zero (p t) ht hδt hwi0.symm, ← hwi0]
          simp
        · rw [tailJ1_eq_of_pos hpt hwi_pos]
          have hu : 0 < (1 + δ t) * t / ω t i := by positivity
          have hhi := (stdCauchyTail_lt_inv_pi_mul hu).le
          have h1 : 1 / (π * ((1 + δ t) * t / ω t i)) = ω t i / (π * (1 + δ t) * t) := by
            have h1p : 1 + δ t ≠ 0 := by linarith
            field_simp [pi_ne_zero, ht.ne', hwi_pos.ne', h1p]
          linarith
      have hsum_hi : ∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i ≤ 1 / (π * t) := by
        calc ∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i
            ≤ ∑ i : Fin (m t), ω t i / (π * (1 + δ t) * t) :=
              Finset.sum_le_sum fun i _ ↦ hterm_hi i
          _ = (∑ i : Fin (m t), ω t i) / (π * (1 + δ t) * t) := (Finset.sum_div _ _ _).symm
          _ = 1 / (π * (1 + δ t) * t) := by rw [hωt.2]
          _ ≤ 1 / (π * t) := by
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              nlinarith [pi_pos, mul_pos hδt ht]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum_hi) (one_div_nonneg.mpr ht.le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    exact False.elim ((one_div_pos.mpr ht).ne' h0)

private theorem hasStdCauchyTailApprox_of_offDiag_isLittleO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hp : ∀ᶠ t in atTop, ∀ i : Fin (m t), HasLaw (p t i) unitUniformMeasure P)
    (hI1 : (fun t : ℝ ↦ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
      pairI1 P (ω t) (p t) (δ t) t i j) =o[atTop] (fun t : ℝ ↦ 1 / t))
    (hAA : (fun t : ℝ ↦ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
      P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j)) =o[atTop]
        (fun t : ℝ ↦ 1 / t))
    (hJ2 : (fun t : ℝ ↦ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
      pairJ2 P (ω t) (p t) (δ t) t i j) =o[atTop] (fun t : ℝ ↦ 1 / t)) :
    HasStdCauchyTailApprox (fun t ↦ P.real {x | t < cctRandomVar (ω t) (p t) x}) := by
  rw [hasStdCauchyTailApprox_iff_sub_inv_pi_mul_isLittleO]
  have hI2 := sum_bandI2_isLittleO hδ_pos hδ_zero hω hp
  have hJ1 := sum_tailJ1_sub_isLittleO hδ_pos hδ_zero hω hp
  have h_upper : (fun t : ℝ ↦
      (∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i)) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
    hJ1.add (hI1.add hI2)
  have h_lower : (fun t : ℝ ↦
      ((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
            P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j))) =o[atTop]
        (fun t : ℝ ↦ 1 / t) :=
    hJ1.sub (hJ2.add hAA)
  have h_env : (fun t : ℝ ↦
      ‖((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
            P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j))‖ +
      ‖(∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i)‖) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
    h_lower.norm_left.add h_upper.norm_left
  refine Asymptotics.IsBigO.trans_isLittleO ?_ h_env
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hδt.eventually (eventually_gt_atTop (0 : ℝ)), hω, hp] with t _ hδt_pos hωt hpt
  have hm_pos : 0 < m t := by
    by_contra hm0
    have hm_eq : m t = 0 := Nat.eq_zero_of_not_pos hm0
    have : IsEmpty (Fin (m t)) := ⟨fun i ↦ Nat.not_lt_zero i.1 (hm_eq ▸ i.2)⟩
    have hsum0 := hωt.2
    simp at hsum0
  have hdecomp := measureReal_cct_gt_eq_add hm_pos (ω := ω t) hpt (δ t) t
  have hBonf := bonferroni_finset (P := P) Finset.univ (eventA (ω t) (p t) (δ t) t)
    (fun i _ ↦ nullMeasurableSet_eventA hpt (δ t) t i)
  have hA_union : (⋃ i ∈ (Finset.univ : Finset (Fin (m t))), eventA (ω t) (p t) (δ t) t i) =
      unionEventA (ω t) (p t) (δ t) t := by
    ext x
    simp [unionEventA]
  rw [hA_union] at hBonf
  have hB_le := measureReal_interEventB_le (P := P) hm_pos (ω t) (p t) (δ t) t hδt_pos
  have hB_nonneg : 0 ≤ P.real (interEventB (ω t) (p t) (δ t) t) := measureReal_nonneg
  have hsum_A : ∑ i : Fin (m t), P.real (eventA (ω t) (p t) (δ t) t i) =
      (∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) -
        ∑ i : Fin (m t), tailJ2 P (ω t) (p t) (δ t) t i := by
    simp_rw [measureReal_eventA_eq_sub hpt (δ t) t]
    rw [Finset.sum_sub_distrib]
  have hJ2_sum_le : ∑ i : Fin (m t), tailJ2 P (ω t) (p t) (δ t) t i ≤
      ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j :=
    Finset.sum_le_sum fun i _ ↦ tailJ2_le_sum hm_pos (ω t) (p t) (δ t) t hδt_pos i
  have hJ2_sum_nonneg : 0 ≤ ∑ i : Fin (m t), tailJ2 P (ω t) (p t) (δ t) t i :=
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have h_lo_ineq : ((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
      ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
        ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
          P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j)) ≤
      P.real {x | t < cctRandomVar (ω t) (p t) x} - 1 / (π * t) := by
    linarith [hBonf.1]
  have h_hi_ineq : P.real {x | t < cctRandomVar (ω t) (p t) x} - 1 / (π * t) ≤
      (∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i) := by
    linarith [hBonf.2]
  have h_rhs_nonneg : 0 ≤
      ‖((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
            P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j))‖ +
      ‖(∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i)‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [one_mul, Real.norm_of_nonneg h_rhs_nonneg, Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := neg_abs_le (((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
      ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
        ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
          P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j)))
    rw [← Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ‖(∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i)‖ := norm_nonneg _
    linarith
  · have h1 := le_abs_self ((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t) +
      ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j) +
        ∑ i : Fin (m t), bandI2 P (ω t) (p t) (δ t) t i))
    rw [← Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ‖((∑ i : Fin (m t), tailJ1 P (ω t) (p t) (δ t) t i) - 1 / (π * t)) -
        ((∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j) +
          ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
            P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j))‖ := norm_nonneg _
    linarith

/-! ### 5. Theorem 1: Fixed-Dimension Cauchy Tail Null Distribution (`\label{th1}`) -/

private theorem isLittleO_finset_sum {ι α E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F]
    {l : Filter α} {s : Finset ι} {f : ι → α → F} {g : α → E}
    (hf : ∀ i ∈ s, f i =o[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Asymptotics.isLittleO_zero g l
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Theorem 1 (`\label{th1}`, `ArkivCCT.tex:127–129`, proof `351–425`): if `p_1, ..., p_m` are
standard uniform `U(0, 1)` random variables satisfying condition (D1) (`SatisfiesCondD1 P ω p`),
then `lim_{t → ∞} P(CCT > t) / (0.5 - arctan(t) / π) = 1`. -/
theorem theorem1_cct_tail_fixed_m {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hω : IsCctWeights ω)
    (hp_unif : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P)
    (hD1 : SatisfiesCondD1 P ω p) :
    HasStdCauchyTailApprox (fun t ↦ P.real {x | t < cctRandomVar ω p x}) := by
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, hD1_pair⟩ := hD1
  have hδ_lt_one : ∀ᶠ t in atTop, δ t < 1 :=
    hδ_zero.eventually (Iio_mem_nhds zero_lt_one)
  refine hasStdCauchyTailApprox_of_offDiag_isLittleO hδ_pos hδ_zero hδt
    (Eventually.of_forall fun _ ↦ hω) (Eventually.of_forall fun _ ↦ hp_unif) ?_ ?_ ?_
  · have h_inner : ∀ i : Fin m, (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        pairI1 P ω p (δ t) t i j) =o[atTop] (fun t : ℝ ↦ 1 / t) := fun i ↦
      isLittleO_finset_sum fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        refine Asymptotics.IsBigO.trans_isLittleO ?_ (hD1_pair hij).1
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hδ_lt_one] with t ht hδt_pos hδt1
        have h0 : 0 ≤ pairI1 P ω p (δ t) t i j := measureReal_nonneg
        rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg measureReal_nonneg]
        exact pairI1_le_condD1Event1 hω hp_unif ht hδt_pos hδt1 hij
    exact isLittleO_finset_sum fun i _ ↦ h_inner i
  · have h_inner : ∀ i : Fin m, (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        P.real (eventA ω p (δ t) t i ∩ eventA ω p (δ t) t j)) =o[atTop]
          (fun t : ℝ ↦ 1 / t) := fun i ↦
      isLittleO_finset_sum fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        refine Asymptotics.IsBigO.trans_isLittleO ?_ (hD1_pair hij).1
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos] with t ht hδt_pos
        rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
        exact inter_eventA_le_condD1Event1 hω hp_unif ht hδt_pos hij
    exact isLittleO_finset_sum fun i _ ↦ h_inner i
  · have h_inner : ∀ i : Fin m, (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        pairJ2 P ω p (δ t) t i j) =o[atTop] (fun t : ℝ ↦ 1 / t) := fun i ↦
      isLittleO_finset_sum fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        refine Asymptotics.IsBigO.trans_isLittleO ?_ (hD1_pair hij).2
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos] with t ht hδt_pos
        have h0 : 0 ≤ pairJ2 P ω p (δ t) t i j := measureReal_nonneg
        rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg measureReal_nonneg]
        exact pairJ2_le_condD1Event2 hω hp_unif ht hδt_pos hij
    exact isLittleO_finset_sum fun i _ ↦ h_inner i

/-! ### 6. Uniform Condition (D2) and Theorem 2 for Divergent Dimension (`\label{th2}`) -/

private theorem bddAbove_range_measureReal {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : α → Set Ω) :
    BddAbove (Set.range fun a ↦ P.real (S a)) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private theorem sSup_range_measureReal_nonneg {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : α → Set Ω) :
    0 ≤ sSup (Set.range fun a ↦ P.real (S a)) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    exact measureReal_nonneg.trans (le_csSup (bddAbove_range_measureReal S) ⟨a₀, rfl⟩)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    simp [Set.range_eq_empty]

private theorem sSup_offDiag_le_add_lt {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (E : Fin m → Fin m → Set Ω) :
    sSup (Set.range fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦ P.real (E q.1.1 q.1.2)) ≤
      sSup (Set.range fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ P.real (E q.1.1 q.1.2)) +
      sSup (Set.range fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ P.real (E q.1.2 q.1.1)) := by
  have hbdd_fwd := bddAbove_range_measureReal (P := P)
    fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ E q.1.1 q.1.2
  have hbdd_rev := bddAbove_range_measureReal (P := P)
    fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ E q.1.2 q.1.1
  have hnn1 := sSup_range_measureReal_nonneg (P := P)
    fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ E q.1.1 q.1.2
  have hnn2 := sSup_range_measureReal_nonneg (P := P)
    fun q : {q : Fin m × Fin m // q.1 < q.2} ↦ E q.1.2 q.1.1
  by_cases hne : Nonempty {q : Fin m × Fin m // q.1 ≠ q.2}
  · have : Nonempty {q : Fin m × Fin m // q.1 ≠ q.2} := hne
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have hle := le_csSup hbdd_fwd ⟨⟨(i, j), h⟩, rfl⟩
      linarith
    · have hle := le_csSup hbdd_rev ⟨⟨(j, i), h⟩, rfl⟩
      linarith
  · have : IsEmpty {q : Fin m × Fin m // q.1 ≠ q.2} := not_nonempty_iff.mp hne
    simp [Set.range_eq_empty]
    linarith

/-- Uniform bivariate extreme-tail dependence condition (D2) for divergent dimension `m(t)`
with rate parameter `γ ∈ (0, 1]`: there exists `δ_t > 0` with `δ_t → 0` and `δ_t * t → ∞` such
that the supremum over all off-diagonal pairs `(i, j)` (`i ≠ j`) of both joint tail probabilities
decays at rate `o(1 / t^{1 + γ})`. -/
def SatisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (m : ℝ → ℕ) (ω : ∀ t, Fin (m t) → ℝ) (p : ∀ t, Fin (m t) → Ω → ℝ) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun t ↦ δ t * t) atTop atTop ∧
    (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
      P.real {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
        0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) ∧
    (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
      P.real {x | 0 < p t q.1.1 x ∧
        p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
        1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ))

/-- Definitional unfolding of `SatisfiesCondD2`. -/
theorem satisfiesCondD2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (m : ℝ → ℕ) (ω : ∀ t, Fin (m t) → ℝ) (p : ∀ t, Fin (m t) → Ω → ℝ) :
    SatisfiesCondD2 P γ m ω p ↔
      ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
          P.real {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}))
          =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
          P.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}))
          =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := Iff.rfl

/-- `simp`-normal equivalence characterization of `SatisfiesCondD2`. -/
@[simp]
theorem satisfiesCondD2_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (m : ℝ → ℕ) (ω : ∀ t, Fin (m t) → ℝ) (p : ∀ t, Fin (m t) → Ω → ℝ) :
    SatisfiesCondD2 P γ m ω p ↔
      ∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
          P.real {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}))
          =o[atTop] (fun t : ℝ ↦ (t ^ (1 + γ))⁻¹) ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
          P.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}))
          =o[atTop] (fun t : ℝ ↦ (t ^ (1 + γ))⁻¹) := by
  simp only [SatisfiesCondD2, one_div]

/-- Constructor for `SatisfiesCondD2` from suprema over strictly ordered pairs `i < j`. -/
theorem SatisfiesCondD2.of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (h1_fwd : (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
      P.real {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
        0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (h1_rev : (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
      P.real {x | 0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / t) ∧
        0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / (δ t * t))}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (h2_fwd : (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
      P.real {x | 0 < p t q.1.1 x ∧
        p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
        1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (h2_rev : (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
      P.real {x | 0 < p t q.1.2 x ∧
        p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
        1 - (ω t q.1.1 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.1 x ∧ p t q.1.1 x < 1}))
      =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ))) :
    SatisfiesCondD2 P γ m ω p := by
  refine ⟨δ, hδ_pos, hδ_zero, hδt, ?_, ?_⟩
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ (h1_fwd.add h1_rev)
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with t
    let E₁ : Fin (m t) → Fin (m t) → Set Ω := fun i j ↦
      {x | 0 < p t i x ∧ p t i x < (ω t i / π) * ((m t : ℝ) / t) ∧
        0 < p t j x ∧ p t j x < (ω t j / π) * ((m t : ℝ) / (δ t * t))}
    have hnn_all := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦ E₁ q.1.1 q.1.2
    have hnn_fwd := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦ E₁ q.1.1 q.1.2
    have hnn_rev := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦ E₁ q.1.2 q.1.1
    rw [one_mul, Real.norm_of_nonneg hnn_all, Real.norm_of_nonneg (add_nonneg hnn_fwd hnn_rev)]
    exact sSup_offDiag_le_add_lt E₁
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ (h2_fwd.add h2_rev)
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with t
    let E₂ : Fin (m t) → Fin (m t) → Set Ω := fun i j ↦
      {x | 0 < p t i x ∧ p t i x < (ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
        1 - (ω t j / π) * ((m t : ℝ) / (δ t * t)) < p t j x ∧ p t j x < 1}
    have hnn_all := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦ E₂ q.1.1 q.1.2
    have hnn_fwd := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦ E₂ q.1.1 q.1.2
    have hnn_rev := sSup_range_measureReal_nonneg (P := P)
      fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦ E₂ q.1.2 q.1.1
    rw [one_mul, Real.norm_of_nonneg hnn_all, Real.norm_of_nonneg (add_nonneg hnn_fwd hnn_rev)]
    exact sSup_offDiag_le_add_lt E₂

private theorem isLittleO_sq_mul_of_isBigO_rpow {γ : ℝ} {m : ℝ → ℕ} {S : ℝ → ℝ}
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hS : S =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ))) :
    (fun t : ℝ ↦ (m t : ℝ) ^ 2 * S t) =o[atTop] (fun t : ℝ ↦ 1 / t) := by
  have hm_sq : (fun t : ℝ ↦ (m t : ℝ) ^ 2) =O[atTop] (fun t : ℝ ↦ t ^ γ) := by
    have hpow := hm.pow 2
    refine hpow.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_natCast (t ^ (γ / 2)) 2, ← Real.rpow_mul ht.le]
    norm_num
  have hprod := hm_sq.mul_isLittleO hS
  refine hprod.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_add ht, Real.rpow_one]
  have h1 : t ≠ 0 := ht.ne'
  have h2 : t ^ γ ≠ 0 := (Real.rpow_pos_of_pos ht γ).ne'
  field_simp [h1, h2]

/-- Theorem 2 (`\label{th2}`, `ArkivCCT.tex:174–176`, proof `429–507`): for divergent dimension
`m(t) = O(t^{γ/2})` with `0 < γ ≤ 1`, if `p_{t,i} ~ U(0, 1)` and condition (D2)
(`SatisfiesCondD2 P γ m ω p`) holds, then `lim_{t → ∞} P(CCT > t) / (0.5 - arctan(t) / π) = 1`. -/
theorem theorem2_cct_tail_divergent_m {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    (_hγ0 : 0 < γ) (_hγ1 : γ ≤ 1)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hp_unif : ∀ᶠ t in atTop, ∀ i : Fin (m t), HasLaw (p t i) unitUniformMeasure P)
    (hD2 : SatisfiesCondD2 P γ m ω p) :
    HasStdCauchyTailApprox (fun t ↦ P.real {x | t < cctRandomVar (ω t) (p t) x}) := by
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, hD2_1, hD2_2⟩ := hD2
  have hδ_lt_one : ∀ᶠ t in atTop, δ t < 1 :=
    hδ_zero.eventually (Iio_mem_nhds zero_lt_one)
  let E₁ : ∀ t, {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} → Set Ω := fun t q ↦
    {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
      0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}
  let E₂ : ∀ t, {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} → Set Ω := fun t q ↦
    {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
      1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}
  set S₁ : ℝ → ℝ := fun t ↦ sSup (Set.range fun q ↦ P.real (E₁ t q))
  set S₂ : ℝ → ℝ := fun t ↦ sSup (Set.range fun q ↦ P.real (E₂ t q))
  have hS₁_o : (fun t : ℝ ↦ (m t : ℝ) ^ 2 * S₁ t) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
    isLittleO_sq_mul_of_isBigO_rpow hm hD2_1
  have hS₂_o : (fun t : ℝ ↦ (m t : ℝ) ^ 2 * S₂ t) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
    isLittleO_sq_mul_of_isBigO_rpow hm hD2_2
  have h_card_le : ∀ (t : ℝ) (c : ℝ), 0 ≤ c →
      (∑ i : Fin (m t), ∑ _ ∈ Finset.univ.erase i, c) ≤ (m t : ℝ) ^ 2 * c := by
    intro t c hc
    have h_inner : ∀ i : Fin (m t), (∑ _ ∈ Finset.univ.erase i, c) ≤ (m t : ℝ) * c := by
      intro i
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc
      exact Nat.cast_le.mpr (Finset.card_erase_le.trans (by simp))
    calc ∑ i : Fin (m t), ∑ _ ∈ Finset.univ.erase i, c
        ≤ ∑ _ : Fin (m t), (m t : ℝ) * c := Finset.sum_le_sum fun i _ ↦ h_inner i
      _ = (m t : ℝ) * ((m t : ℝ) * c) := by simp
      _ = (m t : ℝ) ^ 2 * c := by ring
  refine hasStdCauchyTailApprox_of_offDiag_isLittleO hδ_pos hδ_zero hδt hω hp_unif ?_ ?_ ?_
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hS₁_o
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hδ_lt_one, hω, hp_unif] with
      t ht hδt_pos hδt1 hωt hpt
    have hsum_nonneg : 0 ≤ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
        pairI1 P (ω t) (p t) (δ t) t i j :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rw [one_mul, Real.norm_of_nonneg hsum_nonneg,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sSup_range_measureReal_nonneg (E₁ t)))]
    calc ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairI1 P (ω t) (p t) (δ t) t i j
        ≤ ∑ i : Fin (m t), ∑ _ ∈ Finset.univ.erase i, S₁ t := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact (pairI1_le_condD1Event1 hωt hpt ht hδt_pos hδt1 hij).trans
            (le_csSup (bddAbove_range_measureReal (E₁ t)) ⟨⟨(i, j), hij⟩, rfl⟩)
      _ ≤ (m t : ℝ) ^ 2 * S₁ t := h_card_le t (S₁ t) (sSup_range_measureReal_nonneg (E₁ t))
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hS₁_o
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hω, hp_unif] with
      t ht hδt_pos hωt hpt
    have hsum_nonneg : 0 ≤ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
        P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rw [one_mul, Real.norm_of_nonneg hsum_nonneg,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sSup_range_measureReal_nonneg (E₁ t)))]
    calc ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
          P.real (eventA (ω t) (p t) (δ t) t i ∩ eventA (ω t) (p t) (δ t) t j)
        ≤ ∑ i : Fin (m t), ∑ _ ∈ Finset.univ.erase i, S₁ t := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact (inter_eventA_le_condD1Event1 hωt hpt ht hδt_pos hij).trans
            (le_csSup (bddAbove_range_measureReal (E₁ t)) ⟨⟨(i, j), hij⟩, rfl⟩)
      _ ≤ (m t : ℝ) ^ 2 * S₁ t := h_card_le t (S₁ t) (sSup_range_measureReal_nonneg (E₁ t))
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hS₂_o
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos, hω, hp_unif] with
      t ht hδt_pos hωt hpt
    have hsum_nonneg : 0 ≤ ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i,
        pairJ2 P (ω t) (p t) (δ t) t i j :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rw [one_mul, Real.norm_of_nonneg hsum_nonneg,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sSup_range_measureReal_nonneg (E₂ t)))]
    calc ∑ i : Fin (m t), ∑ j ∈ Finset.univ.erase i, pairJ2 P (ω t) (p t) (δ t) t i j
        ≤ ∑ i : Fin (m t), ∑ _ ∈ Finset.univ.erase i, S₂ t := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact (pairJ2_le_condD1Event2 hωt hpt ht hδt_pos hij).trans
            (le_csSup (bddAbove_range_measureReal (E₂ t)) ⟨⟨(i, j), hij⟩, rfl⟩)
      _ ≤ (m t : ℝ) ^ 2 * S₂ t := h_card_le t (S₂ t) (sSup_range_measureReal_nonneg (E₂ t))

/-- Specialization of `theorem2_cct_tail_divergent_m` to the exact integer dimension
`m(t) = ⌊t^{γ/2}⌋₊` (`ArkivCCT.tex:175`). -/
theorem theorem2_cct_tail_floor_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ}
    {ω : ∀ t, Fin ⌊t ^ (γ / 2)⌋₊ → ℝ} {p : ∀ t, Fin ⌊t ^ (γ / 2)⌋₊ → Ω → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hp_unif : ∀ᶠ t in atTop, ∀ i : Fin ⌊t ^ (γ / 2)⌋₊, HasLaw (p t i) unitUniformMeasure P)
    (hD2 : SatisfiesCondD2 P γ (fun t ↦ ⌊t ^ (γ / 2)⌋₊) ω p) :
    HasStdCauchyTailApprox (fun t ↦ P.real {x | t < cctRandomVar (ω t) (p t) x}) := by
  refine theorem2_cct_tail_divergent_m hγ0 hγ1 ?_ hω hp_unif hD2
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact Nat.floor_le (Real.rpow_nonneg ht.le _)

end Papers.arxiv_2107_06040
