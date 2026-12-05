module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_04854.Defs
import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete Random Left-Truncation: Conditional Bivariate Law and At-Risk Identities

This module develops the origination-to-truncation timeline bijection and independence transfer,
Woodroofe support-conditioning invariance, joint conditional probability mass function and
conditional marginal identities over the observable trapezoid, and at-risk, joint at-risk, and
cross-hazard probability identities.

## Main declarations

- **Origination-to-truncation bijection**: `origToTrunc`, `origToTruncEquiv`,
  `origToTrunc_involutive_on`, `bijOn_origToTrunc`, `image_origToTrunc_Icc_eq_ySupport`,
  `indepFun_origToTrunc`.
- **Truncation invariance**: `leftTruncLaw_cond_Ici_Iic_eq`.
- **Joint conditional pmf and conditional marginals**: `jointCondPmf_eq`, `jointCondPmf_of_le`,
  `jointCondPmf_of_lt`, `jointCondPmf_nonneg`, `jointCondPmf_eq_zero_of_notMem_trapezoid`,
  `sum_trapezoid_jointCondPmf`, `jointCondPmf_top_bot_pos`, `truncProb_eq_sum_pmfX_cdfY`,
  `truncProb_eq_sum_pmfY_tailX`, `margXCondPmf_eq_sum_ySupport`, `margXCondPmf_eq`,
  `margXCondPmf_top_pos`, `margXCondPmf_pos_iff`, `margYCondPmf_eq_sum_xSupport`,
  `margYCondPmf_eq`, `margYCondPmf_bot_pos`, `margYCondPmf_top_pos`, `margYCondPmf_pos_iff`.
- **At-risk, joint at-risk, and cross probabilities**: `atRiskProb_eq_sum_trapezoid`,
  `atRiskProb_eq`, `atRiskProb_ge_jointCondPmf_top_bot`, `atRiskProb_pos`,
  `atRiskProb_top_eq_margXCondPmf`, `atRiskProb_bot_eq_margYCondPmf`, `jointAtRiskProb_eq`,
  `jointAtRiskProb_self`, `jointAtRiskProb_comm`, `jointAtRiskProb_top_succ`,
  `jointAtRiskProb_succ_pos`, `jointAtRiskProb_pred_pos`, `atRiskProb_sub_margXCondPmf`,
  `atRiskProb_sub_margYCondPmf`, `crossHazardProb_eq`, `crossHazardProb_self`,
  `crossHazardProb_comm`, `margXCondPmf_max_mul_jointAtRiskProb`, `crossRevHazardProb_eq`,
  `crossRevHazardProb_self`, `crossRevHazardProb_comm`, `margYCondPmf_min_mul_jointAtRiskProb`.

## Source correspondence

- `arXiv:2108.04854`, Section 1 (``, ``):
  origination-to-truncation map `Y = m + \Delta + 1 - T` and independence preservation.
- `arXiv:2108.04854`, Section 2.1–2.2 (``, ``,
  ``, ``): Woodroofe support-conditioning invariance,
  conditional pmf and marginal identities, and at-risk positivity.
- `arXiv:2108.04854`, Section 3 and Appendix B (``, ``,
  ``, ``, ``): joint at-risk and
  cross-probability identities.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2108_04854

/-! ### Origination-to-truncation timeline bijection -/

/-- Maps an origination time `t` on `{1, ..., m}` to the left-truncation threshold
`m + \Delta + 1 - t` on `{\Delta + 1, ..., \Delta + m}`. -/
def origToTrunc (Δ m t : ℕ) : ℕ :=
  m + Δ + 1 - t

lemma origToTrunc_def (Δ m t : ℕ) : origToTrunc Δ m t = m + Δ + 1 - t := by rfl

/-- `origToTrunc Δ m` is an involution on `{0, ..., m + Δ + 1}`. -/
@[simp, grind =]
lemma origToTrunc_involutive_on {Δ m k : ℕ} (hk : k ≤ m + Δ + 1) :
    origToTrunc Δ m (origToTrunc Δ m k) = k := by
  rw [origToTrunc_def, origToTrunc_def]; omega

/-- `origToTrunc Δ m t` lies in `ySupport Δ m` if and only if `t` lies in `{1, ..., m}`. -/
@[grind =]
lemma origToTrunc_mem_ySupport_iff {Δ m t : ℕ} :
    origToTrunc Δ m t ∈ ySupport Δ m ↔ t ∈ Finset.Icc 1 m := by
  rw [origToTrunc_def, mem_ySupport, Finset.mem_Icc]; omega

/-- `origToTrunc Δ m y` lies in `{1, ..., m}` if and only if `y` lies in `ySupport Δ m`. -/
@[grind =]
lemma origToTrunc_mem_Icc_iff {Δ m y : ℕ} :
    origToTrunc Δ m y ∈ Finset.Icc 1 m ↔ y ∈ ySupport Δ m := by
  rw [origToTrunc_def, mem_ySupport, Finset.mem_Icc]; omega

/-- `origToTrunc Δ m` restricts to a bijection from `{1, ..., m}` onto `ySupport Δ m`. -/
lemma bijOn_origToTrunc (Δ m : ℕ) :
    Set.BijOn (origToTrunc Δ m) (Finset.Icc 1 m : Set ℕ) (ySupport Δ m : Set ℕ) := by
  refine Set.BijOn.mk (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun y hy ↦ ?_)
  · exact Finset.mem_coe.mpr (origToTrunc_mem_ySupport_iff.mpr (Finset.mem_coe.mp ht))
  · have h₁ : t₁ ≤ m + Δ + 1 := by have := (Finset.mem_Icc.mp (Finset.mem_coe.mp ht₁)).2; omega
    have h₂ : t₂ ≤ m + Δ + 1 := by have := (Finset.mem_Icc.mp (Finset.mem_coe.mp ht₂)).2; omega
    rw [← origToTrunc_involutive_on h₁, heq, origToTrunc_involutive_on h₂]
  · have hy_le : y ≤ m + Δ + 1 := by have := (mem_ySupport.mp (Finset.mem_coe.mp hy)).2; omega
    exact ⟨origToTrunc Δ m y,
      Finset.mem_coe.mpr (origToTrunc_mem_Icc_iff.mpr (Finset.mem_coe.mp hy)),
      origToTrunc_involutive_on hy_le⟩

/-- Bundled equivalence between the origination support `{1, ..., m}` and `ySupport Δ m`. -/
def origToTruncEquiv (Δ m : ℕ) : Finset.Icc 1 m ≃ ySupport Δ m where
  toFun t := ⟨origToTrunc Δ m t.1, origToTrunc_mem_ySupport_iff.mpr t.2⟩
  invFun y := ⟨origToTrunc Δ m y.1, origToTrunc_mem_Icc_iff.mpr y.2⟩
  left_inv t := Subtype.ext <| origToTrunc_involutive_on <| by
    have := (Finset.mem_Icc.mp t.2).2; omega
  right_inv y := Subtype.ext <| origToTrunc_involutive_on <| by
    have := (mem_ySupport.mp y.2).2; omega

@[simp, grind =]
lemma origToTruncEquiv_apply (Δ m : ℕ) (t : Finset.Icc 1 m) :
    (origToTruncEquiv Δ m t : ℕ) = origToTrunc Δ m t.1 := by rfl

@[simp, grind =]
lemma origToTruncEquiv_symm_apply (Δ m : ℕ) (y : ySupport Δ m) :
    ((origToTruncEquiv Δ m).symm y : ℕ) = origToTrunc Δ m y.1 := by rfl

/-- Imaging `{1, ..., m}` under `origToTrunc Δ m` yields `ySupport Δ m`. -/
@[simp]
lemma image_origToTrunc_Icc_eq_ySupport (Δ m : ℕ) :
    (Finset.Icc 1 m).image (origToTrunc Δ m) = ySupport Δ m := by
  rw [← Finset.coe_inj, Finset.coe_image]
  exact (bijOn_origToTrunc Δ m).image_eq

/-- If lifetime `X` and origination time `T` are independent under `P`, then `X` and the induced
left-truncation threshold `s ↦ origToTrunc Δ m (T s)` are independent under `P`. -/
lemma indepFun_origToTrunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} (Δ m : ℕ) (hXT : IndepFun X T P) :
    IndepFun X (fun s ↦ origToTrunc Δ m (T s)) P :=
  hXT.comp measurable_id .of_discrete

/-! ### Woodroofe support-conditioning invariance -/

/-- If `μY` puts zero mass strictly below `a` and `μX` puts zero mass strictly above `b`, and the
observability event `truncEvent` has nonzero product measure, then conditioning `μX` on
`Set.Ici a` and `μY` on `Set.Iic b` leaves `leftTruncLaw` unchanged. -/
theorem leftTruncLaw_cond_Ici_Iic_eq {μX μY : Measure ℕ} [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {a b : ℕ} (hc : (μX.prod μY) truncEvent ≠ 0)
    (hY : μY (Set.Iio a) = 0) (hX : μX (Set.Ioi b) = 0) :
    leftTruncLaw (ProbabilityTheory.cond μX (Set.Ici a)) (ProbabilityTheory.cond μY (Set.Iic b)) =
      leftTruncLaw μX μY := by
  have hdiff_null : (μX.prod μY) (truncEvent \ (Set.Ici a ×ˢ Set.Iic b)) = 0 := by
    have hsub : truncEvent \ (Set.Ici a ×ˢ Set.Iic b) ⊆
        (Set.univ ×ˢ Set.Iio a) ∪ (Set.Ioi b ×ˢ Set.univ) := by
      rintro ⟨u, v⟩ ⟨hvu, hnot⟩
      rw [mem_truncEvent] at hvu
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iic, not_and_or, not_le] at hnot
      exact hnot.elim (fun hua ↦ Or.inl ⟨Set.mem_univ u, lt_of_le_of_lt hvu hua⟩)
        (fun hbv ↦ Or.inr ⟨lt_of_lt_of_le hbv hvu, Set.mem_univ v⟩)
    have hnull1 : (μX.prod μY) (Set.univ ×ˢ Set.Iio a) = 0 := by
      rw [Measure.prod_prod, hY, mul_zero]
    have hnull2 : (μX.prod μY) (Set.Ioi b ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hX, zero_mul]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  have hinter_eq : ∀ E : Set (ℕ × ℕ),
      (μX.prod μY) ((Set.Ici a ×ˢ Set.Iic b) ∩ (truncEvent ∩ E)) =
        (μX.prod μY) (truncEvent ∩ E) := fun E ↦ by
    refine measure_eq_measure_of_null_sdiff Set.inter_subset_right (measure_mono_null ?_ hdiff_null)
    exact fun p ⟨⟨hp_tr, hpE⟩, hp_not⟩ ↦ ⟨hp_tr, fun hp_ab ↦ hp_not ⟨hp_ab, hp_tr, hpE⟩⟩
  have htr0 : (μX.prod μY) ((Set.Ici a ×ˢ Set.Iic b) ∩ truncEvent) = (μX.prod μY) truncEvent := by
    simpa only [Set.inter_univ] using hinter_eq Set.univ
  have hrect_ne_zero : (μX.prod μY) (Set.Ici a ×ˢ Set.Iic b) ≠ 0 :=
    (measure_pos_of_superset (Set.inter_subset_left (t := truncEvent)) (htr0.symm ▸ hc)).ne'
  have hXa_ne_zero : μX (Set.Ici a) ≠ 0 := by
    rw [Measure.prod_prod] at hrect_ne_zero
    exact left_ne_zero_of_mul hrect_ne_zero
  have hprod_cond :
      (ProbabilityTheory.cond μX (Set.Ici a)).prod (ProbabilityTheory.cond μY (Set.Iic b)) =
        ProbabilityTheory.cond (μX.prod μY) (Set.Ici a ×ˢ Set.Iic b) := by
    refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ ?_
    have hpair : ({(u, v)} : Set (ℕ × ℕ)) = ({u} : Set ℕ) ×ˢ ({v} : Set ℕ) := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hpair, Measure.prod_prod, ProbabilityTheory.cond_apply .of_discrete,
      ProbabilityTheory.cond_apply .of_discrete, ProbabilityTheory.cond_apply .of_discrete,
      Measure.prod_prod, Set.prod_inter_prod, Measure.prod_prod,
      ENNReal.mul_inv (Or.inl hXa_ne_zero) (Or.inl (measure_ne_top μX (Set.Ici a)))]
    ac_rfl
  rw [leftTruncLaw_def, leftTruncLaw_def, hprod_cond,
    ProbabilityTheory.cond_cond_eq_cond_inter .of_discrete .of_discrete]
  refine Measure.ext fun E _ ↦ ?_
  rw [ProbabilityTheory.cond_apply .of_discrete, ProbabilityTheory.cond_apply .of_discrete,
    htr0, Set.inter_assoc, hinter_eq E]

/-! ### Private finite-measure and step helpers -/

private instance instIsFiniteMeasureLeftTruncLaw (μX μY : Measure ℕ) :
    IsFiniteMeasure (leftTruncLaw μX μY) := by
  rw [leftTruncLaw_def]; infer_instance

private lemma leftTruncLaw_real_eq_sum_trapezoid {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (s : Set (ℕ × ℕ)) :
    (leftTruncLaw μX μY).real s =
      ∑ p ∈ trapezoid Δ m ω, s.indicator (fun q ↦ jointCondPmf μX μY q.1 q.2) p := by
  classical
  have hdiff : s \ (s ∩ (trapezoid Δ m ω : Set (ℕ × ℕ))) ⊆ (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ :=
    fun _ hx hmem ↦ hx.2 ⟨hx.1, hmem⟩
  have hnull : (leftTruncLaw μX μY).real (s \ (s ∩ (trapezoid Δ m ω : Set (ℕ × ℕ)))) = 0 := by
    rw [Measure.real, measure_mono_null hdiff (leftTruncLaw_trapezoid_compl_eq_zero h),
      ENNReal.toReal_zero]
  rw [← measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_left hnull]
  have hfin :
      s ∩ (trapezoid Δ m ω : Set (ℕ × ℕ)) =
        (((trapezoid Δ m ω).filter (· ∈ s) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext p; simp [and_comm]
  rw [hfin, ← sum_measureReal_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ s <;> simp [hp, jointCondPmf_def]

lemma tailX_add_one_add_pmfX {μX : Measure ℕ} [IsFiniteMeasure μX] (k : ℕ) :
    pmfX μX k + tailX μX (k + 1) = tailX μX k := by
  rw [pmfX_def, tailX_def, tailX_def]
  have hunion : ({k} : Set ℕ) ∪ Set.Ici (k + 1) = Set.Ici k := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]; omega
  rw [← hunion, measureReal_union (by simp) .of_discrete]

lemma cdfY_sub_one_add_pmfY {μY : Measure ℕ} [IsFiniteMeasure μY] {y : ℕ} (hy : 1 ≤ y) :
    cdfY μY (y - 1) + pmfY μY y = cdfY μY y := by
  rw [cdfY_def, pmfY_def, cdfY_def]
  have hunion : Set.Iic (y - 1) ∪ ({y} : Set ℕ) = Set.Iic y := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint (Set.Iic (y - 1)) ({y} : Set ℕ) := by
    simp only [Set.disjoint_singleton_right, Set.mem_Iic]; omega
  rw [← hunion, measureReal_union hdisj .of_discrete]

lemma tailX_top_eq_pmfX {Δ m ω : ℕ} {μX μY : Measure ℕ}
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    tailX μX ω = pmfX μX ω := by
  rw [tailX_def, pmfX_def, Measure.real, Measure.real]
  congr 1
  refine (measure_eq_measure_of_null_sdiff (by simp) (measure_mono_null ?_ h.hX_supp)).symm
  intro x hx
  simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe,
    mem_xSupport] at hx ⊢
  omega

lemma cdfY_bot_eq_pmfY {Δ m ω : ℕ} {μX μY : Measure ℕ}
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    cdfY μY (Δ + 1) = pmfY μY (Δ + 1) := by
  rw [cdfY_def, pmfY_def, Measure.real, Measure.real]
  congr 1
  refine (measure_eq_measure_of_null_sdiff (by simp) (measure_mono_null ?_ h.hY_supp)).symm
  intro y hy
  simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe,
    mem_ySupport] at hy ⊢
  omega

/-! ### Joint conditional probability mass function -/

/-- Exact piecewise product formula for `jointCondPmf μX μY u v`. -/
lemma jointCondPmf_eq {μX μY : Measure ℕ} [SFinite μY] (u v : ℕ) :
    jointCondPmf μX μY u v =
      if v ≤ u then pmfX μX u * pmfY μY v / truncProb μX μY else 0 := by
  rw [jointCondPmf_def, leftTruncLaw_apply_real]
  split_ifs with hvu
  · have hinter : truncEvent ∩ ({(u, v)} : Set (ℕ × ℕ)) = ({u} : Set ℕ) ×ˢ ({v} : Set ℕ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_prod]
      omega
    rw [hinter, measureReal_prod_prod, ← pmfX_def, ← pmfY_def]
  · have hinter : truncEvent ∩ ({(u, v)} : Set (ℕ × ℕ)) = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false]
      omega
    rw [hinter, measureReal_empty, zero_div]

/-- On the observable region `v ≤ u`, `jointCondPmf` factors as `f(u) g(v) / \alpha`. -/
lemma jointCondPmf_of_le {μX μY : Measure ℕ} [SFinite μY] {u v : ℕ} (hvu : v ≤ u) :
    jointCondPmf μX μY u v = pmfX μX u * pmfY μY v / truncProb μX μY := by
  rw [jointCondPmf_eq, ite_eq_left hvu]

/-- Below the diagonal (`u < v`), `jointCondPmf` vanishes. -/
lemma jointCondPmf_of_lt (μX μY : Measure ℕ) {u v : ℕ} (huv : u < v) :
    jointCondPmf μX μY u v = 0 := by
  rw [jointCondPmf_def, leftTruncLaw_apply_real]
  have hinter : truncEvent ∩ ({(u, v)} : Set (ℕ × ℕ)) = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_empty_iff_false, iff_false]
    omega
  rw [hinter, measureReal_empty, zero_div]

/-- Nonnegativity of `jointCondPmf`. -/
lemma jointCondPmf_nonneg (μX μY : Measure ℕ) (u v : ℕ) : 0 ≤ jointCondPmf μX μY u v := by
  rw [jointCondPmf_def]; exact measureReal_nonneg

/-- Under `IsLeftTruncSupport`, `jointCondPmf` vanishes outside `trapezoid Δ m ω`. -/
lemma jointCondPmf_eq_zero_of_notMem_trapezoid {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {u v : ℕ} (hp : (u, v) ∉ trapezoid Δ m ω) :
    jointCondPmf μX μY u v = 0 := by
  rw [jointCondPmf_def, Measure.real]
  have hsub : ({(u, v)} : Set (ℕ × ℕ)) ⊆ (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ := by
    simpa [Set.singleton_subset_iff] using hp
  rw [measure_mono_null hsub (leftTruncLaw_trapezoid_compl_eq_zero h), ENNReal.toReal_zero]

/-- Under `IsLeftTruncSupport`, `jointCondPmf` sums to `1` over `trapezoid Δ m ω`. -/
lemma sum_trapezoid_jointCondPmf {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    ∑ p ∈ trapezoid Δ m ω, jointCondPmf μX μY p.1 p.2 = 1 := by
  have hprob := isProbabilityMeasure_leftTruncLaw h
  simpa using (leftTruncLaw_real_eq_sum_trapezoid h Set.univ).symm

/-- At the south-east corner `(ω, Δ + 1)` of `trapezoid Δ m ω`, `jointCondPmf` is strictly
positive. -/
lemma jointCondPmf_top_bot_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    0 < jointCondPmf μX μY ω (Δ + 1) := by
  rw [jointCondPmf_of_le h.add_one_le_omega, pmfX_def, pmfY_def]
  exact div_pos (mul_pos h.hX_top_pos h.hY_bot_pos) (truncProb_pos h)

/-! ### Conditional marginals and `truncProb` expansions -/

/-- Conditional `X`-marginal identity `f_*(u) = f(u) G(u) / \alpha`. -/
lemma margXCondPmf_eq {μX μY : Measure ℕ} [SFinite μY] (u : ℕ) :
    margXCondPmf μX μY u = pmfX μX u * cdfY μY u / truncProb μX μY := by
  rw [margXCondPmf_def, leftTruncLaw_apply_real]
  have hinter : truncEvent ∩ {p : ℕ × ℕ | p.1 = u} = ({u} : Set ℕ) ×ˢ Set.Iic u := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iic]
    omega
  rw [hinter, measureReal_prod_prod, ← pmfX_def, ← cdfY_def]

/-- Conditional `Y`-marginal identity `g_*(v) = g(v) \Pr(X \ge v) / \alpha`. -/
lemma margYCondPmf_eq {μX μY : Measure ℕ} [SFinite μY] (v : ℕ) :
    margYCondPmf μX μY v = pmfY μY v * tailX μX v / truncProb μX μY := by
  rw [margYCondPmf_def, leftTruncLaw_apply_real]
  have hinter : truncEvent ∩ {p : ℕ × ℕ | p.2 = v} = Set.Ici v ×ˢ ({v} : Set ℕ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici,
      Set.mem_singleton_iff]
    omega
  rw [hinter, measureReal_prod_prod, ← tailX_def, ← pmfY_def, mul_comm]

/-- Under `IsLeftTruncSupport`, `margXCondPmf` is the column sum of `jointCondPmf` over
`ySupport Δ m`. -/
lemma margXCondPmf_eq_sum_ySupport {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (u : ℕ) :
    margXCondPmf μX μY u = ∑ v ∈ ySupport Δ m, jointCondPmf μX μY u v := by
  rw [margXCondPmf_def, leftTruncLaw_real_eq_sum_trapezoid h]
  by_cases hu : u ∈ xSupport Δ ω
  · have htr :
        ∑ p ∈ trapezoid Δ m ω,
            ({q : ℕ × ℕ | q.1 = u}).indicator (fun q ↦ jointCondPmf μX μY q.1 q.2) p =
          ∑ p ∈ (trapezoid Δ m ω).filter (fun q ↦ q.1 = u), jointCondPmf μX μY p.1 p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 = u <;> simp [hp]
    have hbij :
        ∑ p ∈ (trapezoid Δ m ω).filter (fun q ↦ q.1 = u), jointCondPmf μX μY p.1 p.2 =
          ∑ v ∈ (ySupport Δ m).filter (· ≤ u), jointCondPmf μX μY u v := by
      refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun v hv ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, mem_trapezoid, mem_ySupport] at hp ⊢
        exact ⟨hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
      · simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · simp only [Finset.mem_filter, mem_ySupport] at hv
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_trapezoid]
        exact ⟨⟨mem_xSupport.mp hu, hv.1, hv.2⟩, trivial⟩
      · simp only [Finset.mem_filter] at hp; rw [hp.2]
    rw [htr, hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvu : v ≤ u
    · simp [hvu]
    · simp [hvu, jointCondPmf_of_lt μX μY (lt_of_not_ge hvu)]
  · have h0 : ∀ p ∈ trapezoid Δ m ω,
        ({q : ℕ × ℕ | q.1 = u}).indicator (fun q ↦ jointCondPmf μX μY q.1 q.2) p = 0 := by
      intro p hp
      have hpu : p.1 ≠ u := fun hpu ↦ hu (mem_xSupport.mpr (hpu ▸ (mem_trapezoid.mp hp).1))
      simp [hpu]
    rw [Finset.sum_eq_zero h0]
    exact (Finset.sum_eq_zero fun v _ ↦ jointCondPmf_eq_zero_of_notMem_trapezoid h fun huv ↦
      hu (mem_xSupport.mpr (mem_trapezoid.mp huv).1)).symm

/-- Under `IsLeftTruncSupport`, `margYCondPmf` is the row sum of `jointCondPmf` over
`xSupport Δ ω`. -/
lemma margYCondPmf_eq_sum_xSupport {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (v : ℕ) :
    margYCondPmf μX μY v = ∑ u ∈ xSupport Δ ω, jointCondPmf μX μY u v := by
  rw [margYCondPmf_def, leftTruncLaw_real_eq_sum_trapezoid h]
  by_cases hv : v ∈ ySupport Δ m
  · have htr :
        ∑ p ∈ trapezoid Δ m ω,
            ({q : ℕ × ℕ | q.2 = v}).indicator (fun q ↦ jointCondPmf μX μY q.1 q.2) p =
          ∑ p ∈ (trapezoid Δ m ω).filter (fun q ↦ q.2 = v), jointCondPmf μX μY p.1 p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.2 = v <;> simp [hp]
    have hbij :
        ∑ p ∈ (trapezoid Δ m ω).filter (fun q ↦ q.2 = v), jointCondPmf μX μY p.1 p.2 =
          ∑ u ∈ (xSupport Δ ω).filter (v ≤ ·), jointCondPmf μX μY u v := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun u hu ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, mem_trapezoid, mem_xSupport] at hp ⊢
        exact ⟨hp.1.1, hp.2 ▸ hp.1.2.2⟩
      · simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      · simp only [Finset.mem_filter, mem_xSupport] at hu
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_trapezoid]
        exact ⟨⟨hu.1, mem_ySupport.mp hv, hu.2⟩, trivial⟩
      · simp only [Finset.mem_filter] at hp; rw [hp.2]
    rw [htr, hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hvu : v ≤ u
    · simp [hvu]
    · simp [hvu, jointCondPmf_of_lt μX μY (lt_of_not_ge hvu)]
  · have h0 : ∀ p ∈ trapezoid Δ m ω,
        ({q : ℕ × ℕ | q.2 = v}).indicator (fun q ↦ jointCondPmf μX μY q.1 q.2) p = 0 := by
      intro p hp
      have hpv : p.2 ≠ v := fun hpv ↦ hv (mem_ySupport.mpr (hpv ▸ (mem_trapezoid.mp hp).2.1))
      simp [hpv]
    rw [Finset.sum_eq_zero h0]
    exact (Finset.sum_eq_zero fun u _ ↦ jointCondPmf_eq_zero_of_notMem_trapezoid h fun huv ↦
      hv (mem_ySupport.mpr (mem_trapezoid.mp huv).2.1)).symm

private lemma sum_product_jointCondPmf_eq_one {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    ∑ p ∈ xSupport Δ ω ×ˢ ySupport Δ m, jointCondPmf μX μY p.1 p.2 = 1 := by
  rw [← sum_trapezoid_jointCondPmf h, trapezoid_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hvu : p.2 ≤ p.1
  · simp [hvu]
  · simp [hvu, jointCondPmf_of_lt μX μY (lt_of_not_ge hvu)]

/-- Expansion of `truncProb` as `\sum_{u \in xSupport} f(u) G(u)`. -/
lemma truncProb_eq_sum_pmfX_cdfY {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    truncProb μX μY = ∑ u ∈ xSupport Δ ω, pmfX μX u * cdfY μY u := by
  have hsum : ∑ u ∈ xSupport Δ ω, margXCondPmf μX μY u = 1 := by
    calc
      ∑ u ∈ xSupport Δ ω, margXCondPmf μX μY u
        = ∑ u ∈ xSupport Δ ω, ∑ v ∈ ySupport Δ m, jointCondPmf μX μY u v :=
          Finset.sum_congr rfl fun u _ ↦ margXCondPmf_eq_sum_ySupport h u
      _ = ∑ p ∈ xSupport Δ ω ×ˢ ySupport Δ m, jointCondPmf μX μY p.1 p.2 :=
          (Finset.sum_product _ _ fun p ↦ jointCondPmf μX μY p.1 p.2).symm
      _ = 1 := sum_product_jointCondPmf_eq_one h
  simp_rw [margXCondPmf_eq, ← Finset.sum_div] at hsum
  exact ((div_eq_one_iff_eq (truncProb_pos h).ne').mp hsum).symm

/-- Expansion of `truncProb` as `\sum_{v \in ySupport} g(v) \Pr(X \ge v)`. -/
lemma truncProb_eq_sum_pmfY_tailX {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    truncProb μX μY = ∑ v ∈ ySupport Δ m, pmfY μY v * tailX μX v := by
  have hsum : ∑ v ∈ ySupport Δ m, margYCondPmf μX μY v = 1 := by
    calc
      ∑ v ∈ ySupport Δ m, margYCondPmf μX μY v
        = ∑ v ∈ ySupport Δ m, ∑ u ∈ xSupport Δ ω, jointCondPmf μX μY u v :=
          Finset.sum_congr rfl fun v _ ↦ margYCondPmf_eq_sum_xSupport h v
      _ = ∑ u ∈ xSupport Δ ω, ∑ v ∈ ySupport Δ m, jointCondPmf μX μY u v := Finset.sum_comm
      _ = ∑ p ∈ xSupport Δ ω ×ˢ ySupport Δ m, jointCondPmf μX μY p.1 p.2 :=
          (Finset.sum_product _ _ fun p ↦ jointCondPmf μX μY p.1 p.2).symm
      _ = 1 := sum_product_jointCondPmf_eq_one h
  simp_rw [margYCondPmf_eq, ← Finset.sum_div] at hsum
  exact ((div_eq_one_iff_eq (truncProb_pos h).ne').mp hsum).symm

section CondMarginalPos

variable {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Strict positivity of `margXCondPmf` at the upper endpoint `ω`. -/
lemma margXCondPmf_top_pos (h : IsLeftTruncSupport Δ m ω μX μY) :
    0 < margXCondPmf μX μY ω := by
  rw [margXCondPmf_eq, pmfX_def]
  exact div_pos (mul_pos h.hX_top_pos (h.cdfY_pos h.add_one_le_omega)) (truncProb_pos h)

/-- On `xSupport Δ ω`, `margXCondPmf μX μY u` is strictly positive iff `pmfX μX u` is strictly
positive. -/
lemma margXCondPmf_pos_iff (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ} (hu : u ∈ xSupport Δ ω) :
    0 < margXCondPmf μX μY u ↔ 0 < pmfX μX u := by
  rw [margXCondPmf_eq, div_pos_iff_of_pos_right (truncProb_pos h),
    mul_pos_iff_of_pos_right (h.cdfY_pos_of_mem_xSupport hu)]

/-- Strict positivity of `margYCondPmf` at the lower endpoint `Δ + 1`. -/
lemma margYCondPmf_bot_pos (h : IsLeftTruncSupport Δ m ω μX μY) :
    0 < margYCondPmf μX μY (Δ + 1) := by
  rw [margYCondPmf_eq, pmfY_def]
  exact div_pos (mul_pos h.hY_bot_pos (h.tailX_pos h.add_one_le_omega)) (truncProb_pos h)

/-- Strict positivity of `margYCondPmf` at the upper truncation endpoint `Δ + m`. -/
lemma margYCondPmf_top_pos (h : IsLeftTruncSupport Δ m ω μX μY) :
    0 < margYCondPmf μX μY (Δ + m) := by
  rw [margYCondPmf_eq, pmfY_def]
  exact div_pos (mul_pos h.hY_top_pos (h.tailX_pos h.hm_le)) (truncProb_pos h)

/-- On `ySupport Δ m`, `margYCondPmf μX μY v` is strictly positive iff `pmfY μY v` is strictly
positive. -/
lemma margYCondPmf_pos_iff (h : IsLeftTruncSupport Δ m ω μX μY) {v : ℕ} (hv : v ∈ ySupport Δ m) :
    0 < margYCondPmf μX μY v ↔ 0 < pmfY μY v := by
  rw [margYCondPmf_eq, div_pos_iff_of_pos_right (truncProb_pos h),
    mul_pos_iff_of_pos_right (h.tailX_pos_of_mem_ySupport hv)]

end CondMarginalPos

/-! ### At-risk, joint at-risk, and cross probabilities -/

/-- Under `IsLeftTruncSupport`, `atRiskProb μX μY x` is the sum of `jointCondPmf` over points
`(u, v) ∈ trapezoid Δ m ω` satisfying `v ≤ x ≤ u`. -/
lemma atRiskProb_eq_sum_trapezoid {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (x : ℕ) :
    atRiskProb μX μY x =
      ∑ p ∈ (trapezoid Δ m ω).filter (fun p ↦ p.2 ≤ x ∧ x ≤ p.1),
        jointCondPmf μX μY p.1 p.2 := by
  rw [atRiskProb_def, leftTruncLaw_real_eq_sum_trapezoid h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2 ≤ x ∧ x ≤ p.1 <;> simp [hp]

/-- Product-tail representation `C(x) = G(x) \Pr(X \ge x) / \alpha`. -/
lemma atRiskProb_eq {μX μY : Measure ℕ} [SFinite μY] (x : ℕ) :
    atRiskProb μX μY x = cdfY μY x * tailX μX x / truncProb μX μY := by
  rw [atRiskProb_def, leftTruncLaw_apply_real]
  have hinter : truncEvent ∩ {p : ℕ × ℕ | p.2 ≤ x ∧ x ≤ p.1} = Set.Ici x ×ˢ Set.Iic x := by
    ext ⟨u, v⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici,
      Set.mem_Iic]
    omega
  rw [hinter, measureReal_prod_prod, ← tailX_def, ← cdfY_def, mul_comm]

/-- Uniform lower bound `h_*(\omega, \Delta + 1) \le C(x)` for all `x ∈ xSupport Δ ω`. -/
lemma atRiskProb_ge_jointCondPmf_top_bot {Δ ω : ℕ} (μX μY : Measure ℕ) {x : ℕ}
    (hx : x ∈ xSupport Δ ω) :
    jointCondPmf μX μY ω (Δ + 1) ≤ atRiskProb μX μY x := by
  rw [jointCondPmf_def, atRiskProb_def]
  exact measureReal_mono (Set.singleton_subset_iff.mpr (mem_xSupport.mp hx))

/-- Strict positivity of `atRiskProb` on `xSupport Δ ω`. -/
lemma atRiskProb_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    0 < atRiskProb μX μY x :=
  (jointCondPmf_top_bot_pos h).trans_le (atRiskProb_ge_jointCondPmf_top_bot μX μY hx)

/-- Boundary identity `C(\omega) = f_*(\omega)`. -/
lemma atRiskProb_top_eq_margXCondPmf {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    atRiskProb μX μY ω = margXCondPmf μX μY ω := by
  rw [atRiskProb_eq, margXCondPmf_eq, tailX_top_eq_pmfX h, mul_comm]

/-- Boundary identity `C(\Delta + 1) = g_*(\Delta + 1)`. -/
lemma atRiskProb_bot_eq_margYCondPmf {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    atRiskProb μX μY (Δ + 1) = margYCondPmf μX μY (Δ + 1) := by
  rw [atRiskProb_eq, margYCondPmf_eq, cdfY_bot_eq_pmfY h]

/-- Factored form `c(u, v) = G(\min(u, v)) \Pr(X \ge \max(u, v)) / \alpha` of `jointAtRiskProb`. -/
lemma jointAtRiskProb_eq {μX μY : Measure ℕ} [SFinite μY] (u v : ℕ) :
    jointAtRiskProb μX μY u v =
      cdfY μY (min u v) * tailX μX (max u v) / truncProb μX μY := by
  rw [jointAtRiskProb_def, leftTruncLaw_apply_real]
  have hinter :
      truncEvent ∩ {p : ℕ × ℕ | p.2 ≤ u ∧ u ≤ p.1 ∧ p.2 ≤ v ∧ v ≤ p.1} =
        Set.Ici (max u v) ×ˢ Set.Iic (min u v) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici,
      Set.mem_Iic, max_le_iff, le_min_iff]
    omega
  rw [hinter, measureReal_prod_prod, ← tailX_def, ← cdfY_def, mul_comm]

@[simp, grind =]
lemma jointAtRiskProb_self (μX μY : Measure ℕ) (z : ℕ) :
    jointAtRiskProb μX μY z z = atRiskProb μX μY z := by
  rw [jointAtRiskProb_def, atRiskProb_def]
  congr 1; ext p; simp only [Set.mem_ofPred_eq]; omega

/-- Symmetry `c(u, v) = c(v, u)` of `jointAtRiskProb`. -/
lemma jointAtRiskProb_comm (μX μY : Measure ℕ) (u v : ℕ) :
    jointAtRiskProb μX μY u v = jointAtRiskProb μX μY v u := by
  rw [jointAtRiskProb_def, jointAtRiskProb_def]
  congr 1; ext p; simp only [Set.mem_ofPred_eq]; omega

/-- Vanishing of `jointAtRiskProb` past the upper support endpoint: `c(\omega, \omega + 1) = 0`. -/
lemma jointAtRiskProb_top_succ {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    jointAtRiskProb μX μY ω (ω + 1) = 0 := by
  rw [jointAtRiskProb_eq, Nat.max_eq_right (Nat.le_succ ω)]
  have htail0 : tailX μX (ω + 1) = 0 := by
    rw [tailX_def, Measure.real]
    have hsub : Set.Ici (ω + 1) ⊆ (xSupport Δ ω : Set ℕ)ᶜ := by
      intro x hx
      simp only [Set.mem_Ici, Set.mem_compl_iff, Finset.mem_coe, mem_xSupport] at hx ⊢
      omega
    rw [measure_mono_null hsub h.hX_supp, ENNReal.toReal_zero]
  rw [htail0, mul_zero, zero_div]

/-- Strict positivity `0 < c(x, x + 1)` for `x ∈ xSupport Δ ω` with `x < ω`. -/
lemma jointAtRiskProb_succ_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ∈ xSupport Δ ω) (hlt : x < ω) :
    0 < jointAtRiskProb μX μY x (x + 1) := by
  rw [jointAtRiskProb_eq, Nat.min_eq_left (Nat.le_succ x), Nat.max_eq_right (Nat.le_succ x)]
  exact div_pos (mul_pos (h.cdfY_pos_of_mem_xSupport hx) (h.tailX_pos hlt)) (truncProb_pos h)

/-- Strict positivity `0 < c(y - 1, y)` for `y ∈ yTestSupport Δ m`. -/
lemma jointAtRiskProb_pred_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : y ∈ yTestSupport Δ m) :
    0 < jointAtRiskProb μX μY (y - 1) y := by
  have hy_mem := mem_yTestSupport.mp hy
  rw [jointAtRiskProb_eq, Nat.min_eq_left (Nat.sub_le y 1), Nat.max_eq_right (Nat.sub_le y 1)]
  exact div_pos (mul_pos (h.cdfY_pos (by omega)) (h.tailX_pos (hy_mem.2.trans h.hm_le)))
    (truncProb_pos h)

/-- Step difference identity `C(k) - f_*(k) = c(k, k + 1)`. -/
lemma atRiskProb_sub_margXCondPmf {μX μY : Measure ℕ} [IsFiniteMeasure μX] [SFinite μY] (k : ℕ) :
    atRiskProb μX μY k - margXCondPmf μX μY k = jointAtRiskProb μX μY k (k + 1) := by
  rw [atRiskProb_eq, margXCondPmf_eq, jointAtRiskProb_eq, Nat.min_eq_left (Nat.le_succ k),
    Nat.max_eq_right (Nat.le_succ k), ← tailX_add_one_add_pmfX k]
  ring

/-- Reverse step difference identity `C(y) - g_*(y) = c(y - 1, y)` for `1 ≤ y`. -/
lemma atRiskProb_sub_margYCondPmf {μX μY : Measure ℕ} [IsFiniteMeasure μY] {y : ℕ} (hy : 1 ≤ y) :
    atRiskProb μX μY y - margYCondPmf μX μY y = jointAtRiskProb μX μY (y - 1) y := by
  rw [atRiskProb_eq, margYCondPmf_eq, jointAtRiskProb_eq, Nat.min_eq_left (Nat.sub_le y 1),
    Nat.max_eq_right (Nat.sub_le y 1), ← cdfY_sub_one_add_pmfY hy]
  ring

/-- Factored form `r(u, v) = f(\max(u, v)) G(\min(u, v)) / \alpha` of `crossHazardProb`. -/
lemma crossHazardProb_eq {μX μY : Measure ℕ} [SFinite μY] (u v : ℕ) :
    crossHazardProb μX μY u v = pmfX μX (max u v) * cdfY μY (min u v) / truncProb μX μY := by
  rw [crossHazardProb_def, leftTruncLaw_apply_real]
  have hinter :
      truncEvent ∩ {p : ℕ × ℕ | p.1 = max u v ∧ p.2 ≤ min u v} =
        ({max u v} : Set ℕ) ×ˢ Set.Iic (min u v) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iic]
    have : min u v ≤ max u v := min_le_max
    omega
  rw [hinter, measureReal_prod_prod, ← pmfX_def, ← cdfY_def]

@[simp, grind =]
lemma crossHazardProb_self (μX μY : Measure ℕ) (z : ℕ) :
    crossHazardProb μX μY z z = margXCondPmf μX μY z := by
  rw [crossHazardProb_def, margXCondPmf_def, leftTruncLaw_apply_real, leftTruncLaw_apply_real]
  congr 2; ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, max_self, min_self]
  omega

/-- Symmetry `r(u, v) = r(v, u)` of `crossHazardProb`. -/
lemma crossHazardProb_comm (μX μY : Measure ℕ) (u v : ℕ) :
    crossHazardProb μX μY u v = crossHazardProb μX μY v u := by
  rw [crossHazardProb_def, crossHazardProb_def]
  simp only [max_comm u v, min_comm u v]

/-- Orthogonality cancellation identity `f_*(\max(k, k')) c(k, k') = r(k, k') C(\max(k, k'))`. -/
lemma margXCondPmf_max_mul_jointAtRiskProb {μX μY : Measure ℕ} [SFinite μY] (k k' : ℕ) :
    margXCondPmf μX μY (max k k') * jointAtRiskProb μX μY k k' =
      crossHazardProb μX μY k k' * atRiskProb μX μY (max k k') := by
  rw [margXCondPmf_eq, jointAtRiskProb_eq, crossHazardProb_eq, atRiskProb_eq]; ring

/-- Factored form `s(u, v) = g(\min(u, v)) \Pr(X \ge \max(u, v)) / \alpha` of
`crossRevHazardProb`. -/
lemma crossRevHazardProb_eq {μX μY : Measure ℕ} [SFinite μY] (u v : ℕ) :
    crossRevHazardProb μX μY u v = pmfY μY (min u v) * tailX μX (max u v) / truncProb μX μY := by
  rw [crossRevHazardProb_def, leftTruncLaw_apply_real]
  have hinter :
      truncEvent ∩ {p : ℕ × ℕ | p.2 = min u v ∧ max u v ≤ p.1} =
        Set.Ici (max u v) ×ˢ ({min u v} : Set ℕ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici,
      Set.mem_singleton_iff]
    have : min u v ≤ max u v := min_le_max
    omega
  rw [hinter, measureReal_prod_prod, ← tailX_def, ← pmfY_def, mul_comm]

@[simp, grind =]
lemma crossRevHazardProb_self (μX μY : Measure ℕ) (z : ℕ) :
    crossRevHazardProb μX μY z z = margYCondPmf μX μY z := by
  rw [crossRevHazardProb_def, margYCondPmf_def, leftTruncLaw_apply_real, leftTruncLaw_apply_real]
  congr 2; ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_truncEvent, Set.mem_ofPred_eq, min_self, max_self]
  omega

/-- Symmetry `s(u, v) = s(v, u)` of `crossRevHazardProb`. -/
lemma crossRevHazardProb_comm (μX μY : Measure ℕ) (u v : ℕ) :
    crossRevHazardProb μX μY u v = crossRevHazardProb μX μY v u := by
  rw [crossRevHazardProb_def, crossRevHazardProb_def]
  simp only [min_comm u v, max_comm u v]

/-- Reverse orthogonality cancellation identity
`g_*(\min(k, k')) c(k, k') = s(k, k') C(\min(k, k'))`. -/
lemma margYCondPmf_min_mul_jointAtRiskProb {μX μY : Measure ℕ} [SFinite μY] (k k' : ℕ) :
    margYCondPmf μX μY (min k k') * jointAtRiskProb μX μY k k' =
      crossRevHazardProb μX μY k k' * atRiskProb μX μY (min k k') := by
  rw [margYCondPmf_eq, jointAtRiskProb_eq, crossRevHazardProb_eq, atRiskProb_eq]; ring

end Papers.arxiv_2108_04854
