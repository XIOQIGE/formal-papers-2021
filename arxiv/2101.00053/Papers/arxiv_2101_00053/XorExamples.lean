module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.Topological.DevaneyChaos
public import Papers.arxiv_2101_00053.Defs

/-!
# Unit-Interval Rescaling and Chaotic/Non-Chaotic Fuzzy XOR Examples

This module formalizes unit-interval invariance and affine rescaling together with the first two
worked examples of Chemlal's paper on combining chaotic interval maps via fuzzy logic XOR, using
standard Lean axioms.

## Main declarations

- Rescaling & invariance: `mapsTo_mapXor_unitIcc_self`, `continuousOn_mapXor_unitIcc`,
  `continuous_restrict_mapXor_unitIcc`, `unitRescaleHomeomorph`, `unitRescaleSelfMap`,
  `isTopologicalConjugacy_unitRescaleHomeomorph`, `isMetricDevaneyChaoticOn_iff_unitRescale`,
  `not_mapsTo_mapXor_arbitrary_Icc`.
- Example 3 (logistic $r = 39 / 10$ XOR tent): `mapsTo_ex1CombinedMap_unitIcc`,
  `continuous_ex1CombinedMap`, `ex1PrintedCombinedMap_zero`, `ex1CombinedMap_le_of_mem_unitIcc`,
  `ex1CombinedMap_fixedPoints_unitIcc`, `ex1CombinedMap_eq_zero_iff_unitIcc`,
  `ex1CombinedMap_basin_zero`, `ex1CombinedMap_basin_three_thirteenths`,
  `ex1CombinedMap_asymptotically_stable_fixedPt`,
  `ex1CombinedMap_globally_asymptotically_stable_basin`, `ex1CombinedMap_unstable_zero`,
  `not_isTopologicallyTransitive_ex1CombinedMap_unitIcc`,
  `not_isMetricDevaneyChaoticOn_ex1CombinedMap`.
- Example 4 (tent XOR inverted tent): `unitReflectionHomeomorph`, `invertedTentMapIcc`,
  `invertedTentMap_conj_tentMap`, `isMetricDevaneyChaoticOn_invertedTentMap_unitIcc`,
  `mapXor_tentMap_invertedTentMap_eq`, `mapXor_tentMap_invertedTentMap_iterate_eq`,
  `xorTentMapIcc`, `xorTentMapIcc_conj_tentMapIcc_sq`,
  `isTopologicallyExactOn_mapXor_tentMap_invertedTentMap`,
  `isTopologicallyMixingOn_mapXor_tentMap_invertedTentMap`,
  `isTopologicallyMixing_mapXor_tentMap_invertedTentMap`, `isMetricDevaneyChaotic_xorTentMapIcc`,
  `isMetricDevaneyChaoticOn_mapXor_tentMap_invertedTentMap`.
-/

public section

namespace Papers.arxiv_2101_00053

open Filter Function Set
open scoped Topology

/-! ### 1. Invariance of `[0, 1]` and interval rescaling -/

section UnitIntervalInvarianceAndRescaling

/-- Combining two self-maps of $[0, 1]$ by `mapXor` preserves $[0, 1]$. -/
theorem mapsTo_mapXor_unitIcc_self {f g : ℝ → ℝ}
    (hf : MapsTo f (Icc 0 1) (Icc 0 1)) (hg : MapsTo g (Icc 0 1) (Icc 0 1)) :
    MapsTo (mapXor f g) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc hf hg

/-- If $f$ and $g$ are continuous on $[0, 1]$, then `mapXor f g` is continuous on $[0, 1]$. -/
theorem continuousOn_mapXor_unitIcc {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (mapXor f g) (Icc 0 1) :=
  continuousOn_mapXor hf hg

/-- The restricted fuzzy XOR combination of two continuous self-maps of $[0, 1]$ is a continuous
self-map of `↥(Set.Icc (0 : ℝ) 1)`. -/
theorem continuous_restrict_mapXor_unitIcc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hg_maps : MapsTo g (Icc 0 1) (Icc 0 1))
    (hf_cont : ContinuousOn f (Icc 0 1)) (hg_cont : ContinuousOn g (Icc 0 1)) :
    Continuous ((mapsTo_mapXor_unitIcc_self hf_maps hg_maps).restrict
      (mapXor f g) (Icc 0 1) (Icc 0 1)) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_mapXor_unitIcc hf_cont hg_cont)).subtype_mk _

/-- Affine rescaling homeomorphism from $[a, b]$ ($a < b$) onto $[0, 1]$, sending $x$ to
$(x - a) / (b - a)$ with inverse $y \mapsto a + (b - a) y$. -/
noncomputable def unitRescaleHomeomorph {a b : ℝ} (hab : a < b) :
    ↥(Icc a b) ≃ₜ ↥(Icc (0 : ℝ) 1) where
  toFun x := ⟨(x.1 - a) / (b - a),
    div_nonneg (sub_nonneg.mpr x.2.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right x.2.2 a)⟩
  invFun y := ⟨a + (b - a) * y.1,
    by nlinarith [(sub_pos.mpr hab).le, y.2.1], by nlinarith [(sub_pos.mpr hab).le, y.2.2]⟩
  left_inv x := Subtype.ext (by have := (sub_pos.mpr hab).ne'; field_simp; ring)
  right_inv y := Subtype.ext (by have := (sub_pos.mpr hab).ne'; field_simp; ring)
  continuous_toFun :=
    ((continuous_subtype_val.sub continuous_const).div_const (b - a)).subtype_mk _
  continuous_invFun :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

/-- Coercion to $\mathbb{R}$ of `unitRescaleHomeomorph hab x`. -/
@[simp, grind =]
theorem coe_unitRescaleHomeomorph_apply {a b : ℝ} (hab : a < b) (x : ↥(Icc a b)) :
    (unitRescaleHomeomorph hab x : ℝ) = (x.1 - a) / (b - a) := by rfl

/-- Coercion to $\mathbb{R}$ of `(unitRescaleHomeomorph hab).symm y`. -/
@[simp, grind =]
theorem coe_unitRescaleHomeomorph_symm_apply {a b : ℝ} (hab : a < b) (y : ↥(Icc (0 : ℝ) 1)) :
    ((unitRescaleHomeomorph hab).symm y : ℝ) = a + (b - a) * y.1 := by rfl

/-- Conjugation of `hf.restrict f (Icc a b) (Icc a b)` to a self-map of $[0, 1]$ via
`unitRescaleHomeomorph hab`. -/
noncomputable def unitRescaleSelfMap {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc a b) (Icc a b)) : ↥(Icc (0 : ℝ) 1) → ↥(Icc (0 : ℝ) 1) :=
  unitRescaleHomeomorph hab ∘ hf.restrict f (Icc a b) (Icc a b) ∘
    (unitRescaleHomeomorph hab).symm

/-- Definitional unfolding of `unitRescaleSelfMap`. -/
theorem unitRescaleSelfMap_def {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc a b) (Icc a b)) :
    unitRescaleSelfMap hab hf =
      unitRescaleHomeomorph hab ∘ hf.restrict f (Icc a b) (Icc a b) ∘
        (unitRescaleHomeomorph hab).symm := by rfl

/-- Pointwise evaluation formula for `unitRescaleSelfMap`. -/
@[simp, grind =]
theorem coe_unitRescaleSelfMap_apply {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc a b) (Icc a b)) (y : ↥(Icc (0 : ℝ) 1)) :
    (unitRescaleSelfMap hab hf y : ℝ) = (f (a + (b - a) * y.1) - a) / (b - a) := by rfl

/-- `unitRescaleHomeomorph hab` is a topological conjugacy from the restricted map on $[a, b]$
to `unitRescaleSelfMap hab hf` on $[0, 1]$. -/
theorem isTopologicalConjugacy_unitRescaleHomeomorph {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc a b) (Icc a b)) :
    (unitRescaleHomeomorph hab).IsTopologicalConjugacy
      (hf.restrict f (Icc a b) (Icc a b)) (unitRescaleSelfMap hab hf) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  rw [unitRescaleSelfMap_def, Function.comp_apply, Function.comp_apply,
    Homeomorph.symm_apply_apply]

/-- Metric Devaney chaos of $f$ on $[a, b]$ ($a < b$) is equivalent to metric Devaney chaos of its
affine rescaling `unitRescaleSelfMap hab hf` on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_iff_unitRescale {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc a b) (Icc a b)) :
    Dynamics.IsMetricDevaneyChaoticOn f (Icc a b) ↔
      Dynamics.IsMetricDevaneyChaotic (unitRescaleSelfMap hab hf) :=
  (Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo hf).trans
    (isTopologicalConjugacy_unitRescaleHomeomorph hab hf).isMetricDevaneyChaotic_iff

/-- Fuzzy XOR need not preserve closed intervals other than $[0, 1]$: `id` preserves $[1, 2]$,
whereas `mapXor id id 1 = 0 ∉ [1, 2]`. -/
theorem not_mapsTo_mapXor_arbitrary_Icc :
    ∃ a b : ℝ, a < b ∧ ∃ f g : ℝ → ℝ,
      MapsTo f (Icc a b) (Icc a b) ∧ MapsTo g (Icc a b) (Icc a b) ∧
        ¬ MapsTo (mapXor f g) (Icc a b) (Icc a b) := by
  refine ⟨1, 2, by norm_num, id, id, mapsTo_id _, mapsTo_id _, fun h ↦ ?_⟩
  have hmem := h ⟨le_rfl, by norm_num⟩
  rw [mapXor_apply, id_eq, fuzzyXor_self] at hmem
  norm_num at hmem

end UnitIntervalInvarianceAndRescaling

/-! ### 2. Example 3: logistic map ($r = 39 / 10$) XOR tent map -/

section Example1

/-- For every $r \in [0, 4]$, `ex1CombinedMap r` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_ex1CombinedMap_unitIcc {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 4) :
    MapsTo (ex1CombinedMap r) (Icc 0 1) (Icc 0 1) := by
  rw [show ex1CombinedMap r = mapXor (Dynamics.logisticMap r) Dynamics.tentMap from
    funext fun x ↦ by rw [ex1CombinedMap_apply, mapXor_apply]]
  exact mapsTo_mapXor_unitIcc_self
    (Dynamics.mapsTo_logisticMap_unitInterval hr.1 hr.2) Dynamics.mapsTo_tentMap_Icc

/-- For every $r \in \mathbb{R}$, `ex1CombinedMap r` is continuous on $\mathbb{R}$. -/
theorem continuous_ex1CombinedMap (r : ℝ) : Continuous (ex1CombinedMap r) := by
  rw [show ex1CombinedMap r = mapXor (Dynamics.logisticMap r) Dynamics.tentMap from
    funext fun x ↦ by rw [ex1CombinedMap_apply, mapXor_apply]]
  exact continuous_mapXor (Dynamics.continuous_logisticMap r) Dynamics.continuous_tentMap

/-- With the literal printed tent branch formula `printedTentMap`, `ex1PrintedCombinedMap r 0 = 1`
for every $r \in \mathbb{R}$. -/
theorem ex1PrintedCombinedMap_zero (r : ℝ) : ex1PrintedCombinedMap r 0 = 1 := by
  rw [ex1PrintedCombinedMap_apply, Dynamics.logisticMap_zero, printedTentMap_apply,
    ite_eq_left_iff.mpr (by intro h; norm_num at h), fuzzyXor_eq_abs_sub]
  norm_num

/-- Under `printedTentMap`, $0$ is not a fixed point of `ex1PrintedCombinedMap r`. -/
theorem ex1PrintedCombinedMap_zero_ne_zero (r : ℝ) : ex1PrintedCombinedMap r 0 ≠ 0 := by
  rw [ex1PrintedCombinedMap_zero]; norm_num

/-- Under `printedTentMap` at $r = 39 / 10$, $3 / 13$ is not a fixed point of
`ex1PrintedCombinedMap (39 / 10)`. -/
theorem ex1PrintedCombinedMap_three_thirteenths_ne :
    ex1PrintedCombinedMap (39 / 10) (3 / 13) ≠ 3 / 13 := by
  rw [ex1PrintedCombinedMap_apply, Dynamics.logisticMap_apply, printedTentMap_apply,
    ite_eq_left_iff.mpr (by intro h; norm_num at h), fuzzyXor_eq_abs_sub]
  norm_num

/-- Piecewise formula for `ex1CombinedMap (39 / 10)` on $[0, 19 / 39]$. -/
theorem ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (19 / 39)) :
    ex1CombinedMap (39 / 10) x = (19 / 10) * x - (39 / 10) * x ^ 2 := by
  rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
    Dynamics.tentMap_of_le_half (hx.2.trans (by norm_num)),
    abs_of_nonneg (by nlinarith [hx.1, hx.2])]
  ring

/-- Piecewise formula for `ex1CombinedMap (39 / 10)` on $[19 / 39, 1 / 2]$. -/
theorem ex1CombinedMap_eq_of_mem_Icc_nineteen_div_thirtynine_half {x : ℝ}
    (hx : x ∈ Icc (19 / 39 : ℝ) (1 / 2)) :
    ex1CombinedMap (39 / 10) x = (39 / 10) * x ^ 2 - (19 / 10) * x := by
  rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
    Dynamics.tentMap_of_le_half hx.2, abs_of_nonpos (by nlinarith [hx.1])]
  ring

/-- Piecewise formula for `ex1CombinedMap (39 / 10)` on $[1 / 2, 20 / 39]$. -/
theorem ex1CombinedMap_eq_of_mem_Icc_half_twenty_div_thirtynine {x : ℝ}
    (hx : x ∈ Icc (1 / 2 : ℝ) (20 / 39)) :
    ex1CombinedMap (39 / 10) x = (20 - 59 * x + 39 * x ^ 2) / 10 := by
  rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
    Dynamics.tentMap_of_half_le hx.1, abs_of_nonpos (by nlinarith [hx.2])]
  ring

/-- Piecewise formula for `ex1CombinedMap (39 / 10)` on $[20 / 39, 1]$. -/
theorem ex1CombinedMap_eq_of_mem_Icc_twenty_div_thirtynine_one {x : ℝ}
    (hx : x ∈ Icc (20 / 39 : ℝ) 1) :
    ex1CombinedMap (39 / 10) x = (39 * x - 20) * (1 - x) / 10 := by
  rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
    Dynamics.tentMap_of_half_le (le_trans (by norm_num) hx.1),
    abs_of_nonneg (by nlinarith [hx.1, hx.2])]
  ring

/-- Global upper bound on $[0, 1]$: `ex1CombinedMap (39 / 10) x ≤ 361 / 1560`. -/
theorem ex1CombinedMap_le_of_mem_unitIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ex1CombinedMap (39 / 10) x ≤ 361 / 1560 := by
  rcases le_total x (1 / 2) with hx_half | hx_half
  · rcases le_total x (19 / 39) with hx19 | hx19
    · rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine ⟨hx.1, hx19⟩]
      nlinarith [sq_nonneg (x - 19 / 78)]
    · rw [ex1CombinedMap_eq_of_mem_Icc_nineteen_div_thirtynine_half ⟨hx19, hx_half⟩]
      nlinarith [hx19, hx_half]
  · rcases le_total x (20 / 39) with hx20 | hx20
    · rw [ex1CombinedMap_eq_of_mem_Icc_half_twenty_div_thirtynine ⟨hx_half, hx20⟩]
      nlinarith [hx_half, hx20]
    · rw [ex1CombinedMap_eq_of_mem_Icc_twenty_div_thirtynine_one ⟨hx20, hx.2⟩]
      nlinarith [sq_nonneg (x - 59 / 78)]

/-- Strict upper bound `ex1CombinedMap (39 / 10) x < 19 / 39` for all $x \in [0, 1]$. -/
theorem ex1CombinedMap_lt_nineteen_div_thirtynine_of_mem_unitIcc {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ex1CombinedMap (39 / 10) x < 19 / 39 :=
  (ex1CombinedMap_le_of_mem_unitIcc hx).trans_lt (by norm_num)

/-- Strict upper bound `ex1CombinedMap (39 / 10) x < 1 / 2` for all $x \in [0, 1]$. -/
theorem ex1CombinedMap_lt_half_of_mem_unitIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ex1CombinedMap (39 / 10) x < 1 / 2 :=
  (ex1CombinedMap_le_of_mem_unitIcc hx).trans_lt (by norm_num)

/-- Exact fixed-point set of `ex1CombinedMap (39 / 10)` in $[0, 1]$: $\{0, 3 / 13\}$. -/
theorem ex1CombinedMap_fixedPoints_unitIcc :
    {x ∈ Icc (0 : ℝ) 1 | ex1CombinedMap (39 / 10) x = x} = {0, 3 / 13} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    have hx_lt : x < 19 / 39 := hfix ▸ ex1CombinedMap_lt_nineteen_div_thirtynine_of_mem_unitIcc hx
    rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine ⟨hx.1, hx_lt.le⟩] at hfix
    rcases mul_eq_zero.mp (by linarith : x * (9 - 39 * x) = 0) with rfl | h9
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;>
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
          Dynamics.tentMap_apply]
        norm_num

/-- Exact zero set of `ex1CombinedMap (39 / 10)` on $[0, 1]$: $\{0, 19 / 39, 20 / 39, 1\}$. -/
theorem ex1CombinedMap_eq_zero_iff_unitIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ex1CombinedMap (39 / 10) x = 0 ↔ x ∈ ({0, 19 / 39, 20 / 39, 1} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h0
    rcases le_total x (1 / 2) with hx_half | hx_half
    · rcases le_total x (19 / 39) with hx19 | hx19
      · rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine ⟨hx.1, hx19⟩] at h0
        rcases mul_eq_zero.mp (by linarith : x * (19 - 39 * x) = 0) with rfl | h19 <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl (by linarith))
      · rw [ex1CombinedMap_eq_of_mem_Icc_nineteen_div_thirtynine_half ⟨hx19, hx_half⟩] at h0
        rcases mul_eq_zero.mp (by linarith : x * (39 * x - 19) = 0) with rfl | h19 <;>
          first | linarith | exact Or.inr (Or.inl (by linarith))
    · rcases le_total x (20 / 39) with hx20 | hx20
      · rw [ex1CombinedMap_eq_of_mem_Icc_half_twenty_div_thirtynine ⟨hx_half, hx20⟩] at h0
        rcases mul_eq_zero.mp (by linarith : (1 - x) * (20 - 39 * x) = 0) with h1 | h20 <;>
          first | linarith | exact Or.inr (Or.inr (Or.inl (by linarith)))
      · rw [ex1CombinedMap_eq_of_mem_Icc_twenty_div_thirtynine_one ⟨hx20, hx.2⟩] at h0
        rcases mul_eq_zero.mp (by linarith : (39 * x - 20) * (1 - x) = 0) with h20 | h1 <;>
          first | exact Or.inr (Or.inr (Or.inl (by linarith))) |
            exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | rfl) <;>
      · rw [ex1CombinedMap_apply, fuzzyXor_eq_abs_sub, Dynamics.logisticMap_apply,
          Dynamics.tentMap_apply]
        norm_num

private lemma ex1_mapsTo_core :
    MapsTo (ex1CombinedMap (39 / 10)) (Icc (1 / 10) (361 / 1560)) (Icc (1 / 10) (361 / 1560)) := by
  rintro u ⟨hu1, hu2⟩
  have hu19 : u ∈ Icc (0 : ℝ) (19 / 39) := ⟨by linarith, hu2.trans (by norm_num)⟩
  refine ⟨?_, ex1CombinedMap_le_of_mem_unitIcc ⟨hu19.1, hu2.trans (by norm_num)⟩⟩
  rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine hu19]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu1)
    (by linarith : 0 ≤ 19 / 10 - (39 / 10) * (u + 1 / 10))]

private lemma ex1_sub_fixed_contract {u : ℝ} (hu : u ∈ Icc (1 / 10 : ℝ) (361 / 1560)) :
    |ex1CombinedMap (39 / 10) u - 3 / 13| ≤ (61 / 100) * |u - 3 / 13| := by
  rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine
    ⟨by linarith [hu.1], hu.2.trans (by norm_num)⟩,
    show (19 / 10) * u - (39 / 10) * u ^ 2 - 3 / 13 =
      ((10 - 39 * u) / 10) * (u - 3 / 13) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) (abs_nonneg _)

private lemma ex1_iterate_mem_core {u : ℝ} (hu : u ∈ Icc (1 / 10 : ℝ) (361 / 1560)) (n : ℕ) :
    (ex1CombinedMap (39 / 10))^[n] u ∈ Icc (1 / 10 : ℝ) (361 / 1560) ∧
      |(ex1CombinedMap (39 / 10))^[n] u - 3 / 13| ≤ (61 / 100 : ℝ) ^ n * |u - 3 / 13| := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ex1_mapsTo_core ih.1, (ex1_sub_fixed_contract ih.1).trans ?_⟩
    simpa only [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih.2 (by norm_num)

private lemma ex1_tendsto_core {u : ℝ} (hu : u ∈ Icc (1 / 10 : ℝ) (361 / 1560)) :
    Tendsto (fun n : ℕ ↦ (ex1CombinedMap (39 / 10))^[n] u) atTop (𝓝 (3 / 13)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (ex1_iterate_mem_core hu n).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
    Tendsto (fun n : ℕ ↦ (61 / 100 : ℝ) ^ n) atTop (𝓝 0)).mul_const |u - 3 / 13|

private lemma ex1_tendsto_Ioc {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (361 / 1560)) :
    Tendsto (fun n : ℕ ↦ (ex1CombinedMap (39 / 10))^[n] y) atTop (𝓝 (3 / 13)) := by
  have hhit : ∃ k : ℕ, (ex1CombinedMap (39 / 10))^[k] y ∈ Icc (1 / 10 : ℝ) (361 / 1560) := by
    by_contra hno
    have hlow : ∀ k : ℕ, (ex1CombinedMap (39 / 10))^[k] y ∈ Ioo (0 : ℝ) (1 / 10) ∧
        (151 / 100 : ℝ) ^ k * y ≤ (ex1CombinedMap (39 / 10))^[k] y := fun k ↦ by
      induction k with
      | zero => exact ⟨⟨hy.1, lt_of_not_ge fun h ↦ hno ⟨0, h, hy.2⟩⟩, by norm_num⟩
      | succ k ih =>
        have hk19 : (ex1CombinedMap (39 / 10))^[k] y ∈ Icc (0 : ℝ) (19 / 39) :=
          ⟨ih.1.1.le, ih.1.2.le.trans (by norm_num)⟩
        have hstep : (151 / 100 : ℝ) * (ex1CombinedMap (39 / 10))^[k] y ≤
            (ex1CombinedMap (39 / 10))^[k + 1] y := by
          rw [Function.iterate_succ_apply',
            ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine hk19]
          nlinarith [ih.1.1, ih.1.2]
        have hle : (ex1CombinedMap (39 / 10))^[k + 1] y ≤ 361 / 1560 := by
          rw [Function.iterate_succ_apply']
          exact ex1CombinedMap_le_of_mem_unitIcc ⟨hk19.1, hk19.2.trans (by norm_num)⟩
        refine ⟨⟨(mul_pos (by norm_num) ih.1.1).trans_le hstep,
          lt_of_not_ge fun h ↦ hno ⟨k + 1, h, hle⟩⟩, ?_⟩
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans hstep
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / 10 : ℝ) / y) (by norm_num : (1 : ℝ) < 151 / 100)
    have := mul_lt_mul_of_pos_right hk hy.1
    rw [div_mul_cancel₀ _ hy.1.ne'] at this
    linarith [(hlow k).1.2, (hlow k).2]
  obtain ⟨k, hk⟩ := hhit
  rw [← tendsto_add_atTop_iff_nat k]
  simpa only [Function.iterate_add_apply] using ex1_tendsto_core hk

private lemma ex1_tendsto_zero_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmem : x ∈ ({0, 19 / 39, 20 / 39, 1} : Set ℝ)) :
    Tendsto (fun n : ℕ ↦ (ex1CombinedMap (39 / 10))^[n] x) atTop (𝓝 0) := by
  have h0 : ex1CombinedMap (39 / 10) 0 = 0 := by
    rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine ⟨le_rfl, by norm_num⟩]
    norm_num
  have htail : ∀ n : ℕ, (ex1CombinedMap (39 / 10))^[n + 1] x = 0 := fun n ↦ by
    induction n with
    | zero => simpa using (ex1CombinedMap_eq_zero_iff_unitIcc hx).mpr hmem
    | succ n ih => rw [Function.iterate_succ_apply', ih, h0]
  exact (tendsto_add_atTop_iff_nat 1).mp (by simp [htail])

/-- Exact basin of attraction of $3 / 13$ in $[0, 1]$ under `ex1CombinedMap (39 / 10)`: every point
$x \in [0, 1] \setminus \{0, 19 / 39, 20 / 39, 1\}$ converges to $3 / 13$. -/
theorem ex1CombinedMap_basin_three_thirteenths {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (ex1CombinedMap (39 / 10))^[n] x) atTop (𝓝 (3 / 13)) ↔
      x ∉ ({0, 19 / 39, 20 / 39, 1} : Set ℝ) := by
  constructor
  · intro hlim hmem
    exact (by norm_num : (3 / 13 : ℝ) ≠ 0)
      (tendsto_nhds_unique hlim (ex1_tendsto_zero_of_mem hx hmem))
  · intro hnot
    have hy : ex1CombinedMap (39 / 10) x ∈ Ioc (0 : ℝ) (361 / 1560) :=
      ⟨lt_of_le_of_ne (mapsTo_ex1CombinedMap_unitIcc ⟨by norm_num, by norm_num⟩ hx).1
        (Ne.symm (mt (ex1CombinedMap_eq_zero_iff_unitIcc hx).mp hnot)),
        ex1CombinedMap_le_of_mem_unitIcc hx⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Function.iterate_add_apply, Function.iterate_one] using ex1_tendsto_Ioc hy

/-- Exact basin of attraction of $0$ in $[0, 1]$ under `ex1CombinedMap (39 / 10)`:
$\{0, 19 / 39, 20 / 39, 1\}$. -/
theorem ex1CombinedMap_basin_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (ex1CombinedMap (39 / 10))^[n] x) atTop (𝓝 0) ↔
      x ∈ ({0, 19 / 39, 20 / 39, 1} : Set ℝ) := by
  refine ⟨fun hlim ↦ by_contra fun hnot ↦ ?_, ex1_tendsto_zero_of_mem hx⟩
  exact (by norm_num : (0 : ℝ) ≠ 3 / 13)
    (tendsto_nhds_unique hlim ((ex1CombinedMap_basin_three_thirteenths hx).mpr hnot))

/-- The fixed point $3 / 13$ of `ex1CombinedMap (39 / 10)` is locally asymptotically stable on
$\mathbb{R}$. -/
theorem ex1CombinedMap_asymptotically_stable_fixedPt :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (ex1CombinedMap (39 / 10)) (3 / 13) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist]
  have hmem : ∀ u : ℝ, dist u (3 / 13) < 1 / 1560 → u ∈ Icc (1 / 10 : ℝ) (361 / 1560) :=
    fun u hu ↦ by rw [Real.dist_eq, abs_lt] at hu; exact ⟨by linarith, by linarith⟩
  refine ⟨fun ε hε ↦ ⟨min ε (1 / 1560), lt_min hε (by norm_num), fun u hu n ↦ ?_⟩,
    1 / 1560, by norm_num,
    fun u hu ↦ tendsto_iff_dist_tendsto_zero.mp (ex1_tendsto_core (hmem u hu))⟩
  rw [Real.dist_eq] at hu ⊢
  calc |(ex1CombinedMap (39 / 10))^[n] u - 3 / 13|
      ≤ (61 / 100 : ℝ) ^ n * |u - 3 / 13| :=
        (ex1_iterate_mem_core (hmem u (hu.trans_le (min_le_right _ _))) n).2
    _ ≤ 1 * |u - 3 / 13| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)
    _ < ε := by linarith [hu.trans_le (min_le_left ε (1 / 1560))]

/-- The fixed point $3 / 13$ is globally asymptotically stable in the full basin
$[0, 1] \setminus \{0, 19 / 39, 20 / 39, 1\}$. -/
theorem ex1CombinedMap_globally_asymptotically_stable_basin :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (ex1CombinedMap (39 / 10))
      (Icc 0 1 \ {0, 19 / 39, 20 / 39, 1}) (3 / 13) :=
  ⟨ex1CombinedMap_asymptotically_stable_fixedPt.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn
    _, fun _ hx ↦ (ex1CombinedMap_basin_three_thirteenths hx.1).mpr hx.2⟩

/-- The fixed point $0$ of `ex1CombinedMap (39 / 10)` is Lyapunov unstable both relative to $[0, 1]$
and globally on $\mathbb{R}$. -/
theorem ex1CombinedMap_unstable_zero :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (ex1CombinedMap (39 / 10)) (Icc 0 1) 0 ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (ex1CombinedMap (39 / 10)) 0 := by
  have hnot : ¬ Dynamics.IsDiscreteLyapunovStableIn (ex1CombinedMap (39 / 10)) (Icc 0 1) 0 := by
    rw [Dynamics.isDiscreteLyapunovStableIn_iff_dist]
    push Not
    refine ⟨1 / 10, by norm_num, fun δ hδ ↦ ?_⟩
    let x : ℝ := min (δ / 2) (1 / 10)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx_pos.le, (min_le_right _ _).trans (by norm_num)⟩
    have hx_not : x ∉ ({0, 19 / 39, 20 / 39, 1} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff]
      rintro (h | h | h | h) <;> linarith [min_le_right (δ / 2) (1 / 10 : ℝ)]
    obtain ⟨n, hn⟩ := (((ex1CombinedMap_basin_three_thirteenths hx01).mpr hx_not).eventually
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩ :
        Set.Ioo (1 / 10 : ℝ) (4 / 10) ∈ 𝓝 (3 / 13 : ℝ))).exists
    refine ⟨x, hx01, ?_, n, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hn.1])]; exact hn.1.le
  exact ⟨hnot, fun h ↦ hnot (h.isDiscreteLyapunovStableIn (Icc 0 1))⟩

/-- The restriction of `ex1CombinedMap (39 / 10)` to $[0, 1]$ is not topologically transitive. -/
theorem not_isTopologicallyTransitive_ex1CombinedMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      ((mapsTo_ex1CombinedMap_unitIcc (by norm_num : (39 / 10 : ℝ) ∈ Icc 0 4)).restrict
        (ex1CombinedMap (39 / 10)) (Icc 0 1) (Icc 0 1)) := by
  intro htrans
  let hmaps := mapsTo_ex1CombinedMap_unitIcc (by norm_num : (39 / 10 : ℝ) ∈ Icc 0 4)
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := Dynamics.isTopologicallyTransitive_iff.mp htrans
    (Subtype.val ⁻¹' Ioo 0 (1 / 2)) (Subtype.val ⁻¹' Ioi (1 / 2))
    (isOpen_Ioo.preimage continuous_subtype_val) ⟨⟨1 / 4, by norm_num, by norm_num⟩, by norm_num⟩
    (isOpen_Ioi.preimage continuous_subtype_val) ⟨⟨3 / 4, by norm_num, by norm_num⟩, by norm_num⟩
  have hcoe : ((hmaps.restrict (ex1CombinedMap (39 / 10)) (Icc 0 1) (Icc 0 1))^[n] x : ℝ) =
      (ex1CombinedMap (39 / 10))^[n] x.1 :=
    Function.Semiconj.iterate_right
      (fun _ ↦ rfl : Semiconj Subtype.val
        (hmaps.restrict (ex1CombinedMap (39 / 10)) (Icc 0 1) (Icc 0 1))
        (ex1CombinedMap (39 / 10))) n x
  have hy_gt : (1 / 2 : ℝ) < (ex1CombinedMap (39 / 10))^[n] x.1 := by
    change (1 / 2 : ℝ) < _ at hyV; rwa [hcoe] at hyV
  rcases n with _ | n
  · exact not_lt_of_ge hxU.2.le hy_gt
  · have hmem : (ex1CombinedMap (39 / 10))^[n] x.1 ∈ Icc (0 : ℝ) 1 := (hmaps.iterate n) x.2
    rw [Function.iterate_succ_apply'] at hy_gt
    exact not_lt_of_ge (ex1CombinedMap_lt_half_of_mem_unitIcc hmem).le hy_gt

/-- `ex1CombinedMap (39 / 10)` is not Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_ex1CombinedMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn (ex1CombinedMap (39 / 10)) (Icc 0 1) := by
  intro h
  have hmaps := mapsTo_ex1CombinedMap_unitIcc (by norm_num : (39 / 10 : ℝ) ∈ Icc 0 4)
  exact not_isTopologicallyTransitive_ex1CombinedMap_unitIcc
    ((Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps).mp h).isTopologicallyTransitive

end Example1

/-! ### 3. Example 4: tent map XOR inverted tent map -/

section Example2

/-- Reflection homeomorphism $x \mapsto 1 - x$ on $[0, 1]$. -/
noncomputable def unitReflectionHomeomorph : ↥(Icc (0 : ℝ) 1) ≃ₜ ↥(Icc (0 : ℝ) 1) where
  toFun x := ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun y := ⟨1 - y.1, by linarith [y.2.2], by linarith [y.2.1]⟩
  left_inv x := Subtype.ext (by ring)
  right_inv y := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Coercion to $\mathbb{R}$ of `unitReflectionHomeomorph x`. -/
@[simp, grind =]
theorem coe_unitReflectionHomeomorph_apply (x : ↥(Icc (0 : ℝ) 1)) :
    (unitReflectionHomeomorph x : ℝ) = 1 - x.1 := by rfl

/-- Coercion to $\mathbb{R}$ of `unitReflectionHomeomorph.symm y`. -/
@[simp, grind =]
theorem coe_unitReflectionHomeomorph_symm_apply (y : ↥(Icc (0 : ℝ) 1)) :
    (unitReflectionHomeomorph.symm y : ℝ) = 1 - y.1 := by rfl

/-- Restriction of `invertedTentMap` to $[0, 1]$. -/
noncomputable def invertedTentMapIcc : ↥(Icc (0 : ℝ) 1) → ↥(Icc (0 : ℝ) 1) :=
  mapsTo_invertedTentMap_unitIcc.restrict invertedTentMap (Icc 0 1) (Icc 0 1)

/-- Definitional unfolding of `invertedTentMapIcc`. -/
theorem invertedTentMapIcc_def :
    invertedTentMapIcc =
      mapsTo_invertedTentMap_unitIcc.restrict invertedTentMap (Icc 0 1) (Icc 0 1) := by rfl

/-- Coercion to $\mathbb{R}$ of `invertedTentMapIcc x`. -/
@[simp, grind =]
theorem coe_invertedTentMapIcc (x : ↥(Icc (0 : ℝ) 1)) :
    (invertedTentMapIcc x : ℝ) = invertedTentMap x.1 := by rfl

/-- Topological conjugacy between `invertedTentMapIcc` and `Dynamics.tentMapIcc` via the
reflection homeomorphism $x \mapsto 1 - x$. -/
theorem invertedTentMap_conj_tentMap :
    unitReflectionHomeomorph.IsTopologicalConjugacy invertedTentMapIcc Dynamics.tentMapIcc := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x; ext
  rw [coe_unitReflectionHomeomorph_apply, coe_invertedTentMapIcc,
    invertedTentMap_eq_one_sub_tentMap, Dynamics.coe_tentMapIcc,
    coe_unitReflectionHomeomorph_apply, Dynamics.tentMap_one_sub]
  ring

/-- `invertedTentMapIcc` is metric Devaney chaotic on `↥(Set.Icc (0 : ℝ) 1)`. -/
theorem isMetricDevaneyChaotic_invertedTentMapIcc :
    Dynamics.IsMetricDevaneyChaotic invertedTentMapIcc :=
  invertedTentMap_conj_tentMap.isMetricDevaneyChaotic_iff.mpr
    Dynamics.isMetricDevaneyChaotic_tentMapIcc

/-- `invertedTentMap` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_invertedTentMap_unitIcc :
    Dynamics.IsMetricDevaneyChaoticOn invertedTentMap (Icc 0 1) :=
  (Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo mapsTo_invertedTentMap_unitIcc).mpr
    (invertedTentMapIcc_def ▸ isMetricDevaneyChaotic_invertedTentMapIcc)

/-- Pointwise identity `mapXor Dynamics.tentMap invertedTentMap x = 1 - Dynamics.tentMap^[2] x`.
-/
theorem mapXor_tentMap_invertedTentMap_apply (x : ℝ) :
    mapXor Dynamics.tentMap invertedTentMap x = 1 - Dynamics.tentMap^[2] x := by
  rw [mapXor_eq_abs_sub, invertedTentMap_eq_one_sub_tentMap,
    show Dynamics.tentMap x - (1 - Dynamics.tentMap x) = 2 * Dynamics.tentMap x - 1 by ring,
    Function.iterate_succ_apply', Function.iterate_one,
    Dynamics.tentMap_apply (Dynamics.tentMap x)]
  ring

/-- Function-level identity
`mapXor Dynamics.tentMap invertedTentMap = mirrorMap (Dynamics.tentMap^[2])`. -/
theorem mapXor_tentMap_invertedTentMap_eq :
    mapXor Dynamics.tentMap invertedTentMap = mirrorMap (Dynamics.tentMap^[2]) :=
  funext fun x ↦ (mapXor_tentMap_invertedTentMap_apply x).trans (mirrorMap_apply _ x).symm

/-- Iterated formula for `mapXor Dynamics.tentMap invertedTentMap`: for every $n \ge 1$ and
$x \in \mathbb{R}$,
`(mapXor Dynamics.tentMap invertedTentMap)^[n] x = 1 - Dynamics.tentMap^[2 * n] x`. -/
theorem mapXor_tentMap_invertedTentMap_iterate_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (mapXor Dynamics.tentMap invertedTentMap)^[n] x = 1 - Dynamics.tentMap^[2 * n] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simpa using mapXor_tentMap_invertedTentMap_apply x
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, mapXor_tentMap_invertedTentMap_apply]
    have hstep : Dynamics.tentMap^[2] (1 - Dynamics.tentMap^[2 * (m + 1)] x) =
        Dynamics.tentMap^[2 * (m + 1 + 1)] x := by
      change Dynamics.tentMap (Dynamics.tentMap (1 - Dynamics.tentMap^[2 * (m + 1)] x)) =
        Dynamics.tentMap^[2 * (m + 1 + 1)] x
      rw [Dynamics.tentMap_one_sub, show 2 * (m + 1 + 1) = 2 + 2 * (m + 1) by ring,
        Function.iterate_add_apply]
      rfl
    rw [hstep]

/-- `mapXor Dynamics.tentMap invertedTentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_tentMap_invertedTentMap_unitIcc :
    MapsTo (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self Dynamics.mapsTo_tentMap_Icc mapsTo_invertedTentMap_unitIcc

/-- Restriction of `mapXor Dynamics.tentMap invertedTentMap` to $[0, 1]$. -/
noncomputable def xorTentMapIcc : ↥(Icc (0 : ℝ) 1) → ↥(Icc (0 : ℝ) 1) :=
  mapsTo_mapXor_tentMap_invertedTentMap_unitIcc.restrict
    (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) (Icc 0 1)

/-- Definitional unfolding of `xorTentMapIcc`. -/
theorem xorTentMapIcc_def :
    xorTentMapIcc =
      mapsTo_mapXor_tentMap_invertedTentMap_unitIcc.restrict
        (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) (Icc 0 1) := by rfl

/-- Coercion to $\mathbb{R}$ of `xorTentMapIcc x`. -/
@[simp, grind =]
theorem coe_xorTentMapIcc (x : ↥(Icc (0 : ℝ) 1)) :
    (xorTentMapIcc x : ℝ) = mapXor Dynamics.tentMap invertedTentMap x.1 := by rfl

/-- Topological conjugacy between `xorTentMapIcc` and `Dynamics.tentMapIcc^[2]` via
`unitReflectionHomeomorph`. -/
theorem xorTentMapIcc_conj_tentMapIcc_sq :
    unitReflectionHomeomorph.IsTopologicalConjugacy xorTentMapIcc (Dynamics.tentMapIcc^[2]) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x; ext
  rw [coe_unitReflectionHomeomorph_apply, coe_xorTentMapIcc,
    mapXor_tentMap_invertedTentMap_apply, Dynamics.coe_tentMapIcc_iterate]
  have h2 : Dynamics.tentMap^[2] (unitReflectionHomeomorph x : ℝ) = Dynamics.tentMap^[2] x.1 := by
    rw [coe_unitReflectionHomeomorph_apply]
    change Dynamics.tentMap (Dynamics.tentMap (1 - x.1)) = Dynamics.tentMap (Dynamics.tentMap x.1)
    rw [Dynamics.tentMap_one_sub]
  rw [h2]; ring

/-- Topological exactness on $[0, 1]$ of `mapXor Dynamics.tentMap invertedTentMap` via
`Dynamics.exists_tentMap_iterate_image_eq_Icc`. -/
theorem isTopologicallyExactOn_mapXor_tentMap_invertedTentMap :
    Dynamics.IsTopologicallyExactOn (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) := by
  rw [Dynamics.isTopologicallyExactOn_iff_exists_image_iterate_eq
    mapsTo_mapXor_tentMap_invertedTentMap_unitIcc]
  rintro U ⟨V, hV_open, rfl⟩ hUne
  have hsub : V ∩ Icc (0 : ℝ) 1 ⊆ Icc 0 1 := inter_subset_right
  have hopen : IsOpen ((Subtype.val ⁻¹' (V ∩ Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) := by
    rw [show (Subtype.val ⁻¹' (V ∩ Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1)) = Subtype.val ⁻¹' V from
      by ext x; simp]
    exact hV_open.preimage continuous_subtype_val
  obtain ⟨N, hN⟩ := Dynamics.exists_tentMap_iterate_image_eq_Icc hsub hUne hopen
  refine ⟨max N 1, Subset.antisymm
    ((mapsTo_mapXor_tentMap_invertedTentMap_unitIcc.iterate _).mono_left hsub).image_subset
    fun y hy ↦ ?_⟩
  have hmem : 1 - y ∈ Dynamics.tentMap^[2 * max N 1] '' (V ∩ Icc (0 : ℝ) 1) := by
    rw [hN (2 * max N 1) (by omega)]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨x, hxU, hfx⟩ := hmem
  exact ⟨x, hxU, by rw [mapXor_tentMap_invertedTentMap_iterate_eq (le_max_right N 1), hfx]; ring⟩

/-- Topological mixing on $[0, 1]$ of `mapXor Dynamics.tentMap invertedTentMap`. -/
theorem isTopologicallyMixingOn_mapXor_tentMap_invertedTentMap :
    Dynamics.IsTopologicallyMixingOn (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) := by
  refine isTopologicallyExactOn_mapXor_tentMap_invertedTentMap.isTopologicallyMixingOn ?_
  intro y hy
  have h2 : Dynamics.tentMap^[2] '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    rw [Function.iterate_succ', image_comp, Function.iterate_one, Dynamics.image_tentMap_Icc,
      Dynamics.image_tentMap_Icc]
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Icc (0 : ℝ) 1, Dynamics.tentMap^[2] x = 1 - y := by
    rw [← Set.mem_image]
    rw [h2]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  exact ⟨x, hx, by rw [mapXor_tentMap_invertedTentMap_apply, hfx]; ring⟩

/-- Topological mixing of `xorTentMapIcc` on `↥(Set.Icc (0 : ℝ) 1)`. -/
theorem isTopologicallyMixing_mapXor_tentMap_invertedTentMap :
    Dynamics.IsTopologicallyMixing xorTentMapIcc := by
  refine xorTentMapIcc_conj_tentMapIcc_sq.isTopologicallyMixing_iff.mpr ?_
  rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU_open hU_ne hV_open hV_ne
  obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff.mp
    Dynamics.isTopologicallyMixing_tentMapIcc U V hU_open hU_ne hV_open hV_ne
  exact ⟨N, fun n hn ↦ by rw [← Function.iterate_mul]; exact hN (2 * n) (by omega)⟩

/-- `xorTentMapIcc` is metric Devaney chaotic on `↥(Set.Icc (0 : ℝ) 1)`. -/
theorem isMetricDevaneyChaotic_xorTentMapIcc :
    Dynamics.IsMetricDevaneyChaotic xorTentMapIcc := by
  have : Infinite (Icc (0 : ℝ) 1) := (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype
  refine xorTentMapIcc_conj_tentMapIcc_sq.isMetricDevaneyChaotic_iff.mpr ?_
  rw [Dynamics.isMetricDevaneyChaotic_iff_of_infinite]
  refine ⟨Dynamics.isMetricDevaneyChaotic_tentMapIcc.continuous.iterate 2, ?_, ?_⟩
  · rw [Dynamics.isTopologicallyTransitive_iff]
    intro U V hU_open hU_ne _ hV_ne
    obtain ⟨N, hN⟩ := Dynamics.exists_tentMapIcc_iterate_image_eq_univ hU_open hU_ne
    exact ⟨N, by rw [← Function.iterate_mul, hN (2 * N) (by omega), univ_inter]; exact hV_ne⟩
  · refine Dynamics.isMetricDevaneyChaotic_tentMapIcc.dense_periodicPts.mono ?_
    rintro x ⟨n, hn, hper⟩
    refine ⟨n, hn, ?_⟩
    change ((Dynamics.tentMapIcc^[2])^[n]) x = x
    rw [← Function.iterate_mul, mul_comm]
    exact (hper.mul_const 2).eq

/-- `mapXor Dynamics.tentMap invertedTentMap` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_mapXor_tentMap_invertedTentMap :
    Dynamics.IsMetricDevaneyChaoticOn (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) :=
  (Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo
    mapsTo_mapXor_tentMap_invertedTentMap_unitIcc).mpr
    (xorTentMapIcc_def ▸ isMetricDevaneyChaotic_xorTentMapIcc)

end Example2

end Papers.arxiv_2101_00053
