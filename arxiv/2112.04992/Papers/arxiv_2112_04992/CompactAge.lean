module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The Compactified Age Metric Space

Formalization of the compactified nonnegative age metric $r(\alpha, \alpha')$ on $\mathbb{R}_+$,
its compactness and triangle inequality, comparison with the standard Euclidean topology and Borel
$\sigma$-algebra on $\mathbb{R}_+$, and characterization of $r$-continuous real-valued functions.

## Main declarations

- **Compactified age metric**: `Papers.arxiv_2112_04992.ageOmega`,
  `Papers.arxiv_2112_04992.ageOmega_def`, `Papers.arxiv_2112_04992.ageOmega_zero`,
  `Papers.arxiv_2112_04992.ageOmega_of_pos`, `Papers.arxiv_2112_04992.ageOmega_nonneg`,
  `Papers.arxiv_2112_04992.ageOmega_le_one`, `Papers.arxiv_2112_04992.ageOmega_eq_zero_iff`,
  `Papers.arxiv_2112_04992.tendsto_ageOmega_atTop`,
  `Papers.arxiv_2112_04992.ageMetricDist`, `Papers.arxiv_2112_04992.ageMetricDist_def`,
  `Papers.arxiv_2112_04992.ageMetricDist_triangle`, `Papers.arxiv_2112_04992.CompactAge`,
  `Papers.arxiv_2112_04992.compactAgeEquiv`.
- **Topology & Borel comparison**: `Papers.arxiv_2112_04992.continuous_ofNNReal_compactAge`,
  `Papers.arxiv_2112_04992.isOpen_preimage_ofNNReal`,
  `Papers.arxiv_2112_04992.topologicalSpace_nnreal_le_induced_compactAge`,
  `Papers.arxiv_2112_04992.borel_compactAge_comap_eq`,
  `Papers.arxiv_2112_04992.measurableEquivCompactAge`,
  `Papers.arxiv_2112_04992.continuous_compactAge_iff`,
  `Papers.arxiv_2112_04992.compactAgeContinuousEquiv`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.1 lines 235–320,
Appendix lines 2095–2358):
- `\label{Qh}`, `\label{Qh1pn}`: `ageOmega`, `ageMetricDist`,
  `ageMetricDist_triangle`, `CompactAge` (`MetricSpace`, `CompactSpace`, `CompleteSpace`,
  `SeparableSpace`, `PolishSpace`).
- `\label{Qh2pn}`, `(\ref{Th0})`: `continuous_ofNNReal_compactAge`, `isOpen_preimage_ofNNReal`,
  `topologicalSpace_nnreal_le_induced_compactAge`, `measurableEquivCompactAge`,
  `borel_compactAge_comap_eq`, `continuous_compactAge_iff`, `compactAgeContinuousEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Compactified age metric `r` -/

/-- Auxiliary weight function $\omega(\alpha) = \min(\alpha, \alpha^{-1})$ on $\mathbb{R}_+$ with
$\omega(0) = 0$. -/
def ageOmega (α : ℝ≥0) : ℝ := if α = 0 then 0 else min (α : ℝ) (α : ℝ)⁻¹

/-- Definitional unfolding of `ageOmega`. -/
theorem ageOmega_def (α : ℝ≥0) :
    ageOmega α = if α = 0 then 0 else min (α : ℝ) (α : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem ageOmega_zero : ageOmega 0 = 0 := by simp [ageOmega_def]

/-- Evaluation of `ageOmega` at a strictly positive age. -/
theorem ageOmega_of_pos {α : ℝ≥0} (hα : 0 < α) : ageOmega α = min (α : ℝ) (α : ℝ)⁻¹ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne'

private lemma ageOmega_eq_min (α : ℝ≥0) : ageOmega α = min (α : ℝ) (α : ℝ)⁻¹ := by
  by_cases hα : α = 0
  · subst hα; simp
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- `ageOmega` is always nonnegative. -/
theorem ageOmega_nonneg (α : ℝ≥0) : 0 ≤ ageOmega α := by
  rw [ageOmega_eq_min]; exact le_min α.coe_nonneg (inv_nonneg.mpr α.coe_nonneg)

/-- `ageOmega` is bounded above by `1`. -/
theorem ageOmega_le_one (α : ℝ≥0) : ageOmega α ≤ 1 := by
  rw [ageOmega_eq_min]
  rcases le_or_gt (α : ℝ) 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h.le)

/-- `ageOmega α` vanishes if and only if `α = 0`. -/
@[simp, grind =] theorem ageOmega_eq_zero_iff {α : ℝ≥0} : ageOmega α = 0 ↔ α = 0 := by
  rw [ageOmega_eq_min]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, by rintro rfl; simp⟩
  have hpos : 0 < (α : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
  linarith [lt_min hpos (inv_pos.mpr hpos)]

/-- `ageOmega α` tends to `0` as `α → ∞`. -/
theorem tendsto_ageOmega_atTop : Filter.Tendsto ageOmega Filter.atTop (𝓝 0) := by
  have h_ev : ∀ᶠ α : ℝ≥0 in Filter.atTop, ageOmega α = (α : ℝ)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with α hα
    have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    rw [ageOmega_eq_min, min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1)]
  exact (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id)).congr'
    (EventuallyEq.symm h_ev)

private lemma coe_le_inv_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ x⁻¹ := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [← one_div, le_div_iff₀ (lt_of_le_of_ne hx0 (Ne.symm h0))]; nlinarith

private lemma abs_ageOmega_sub_le (α₁ α₂ : ℝ≥0) :
    |ageOmega α₁ - ageOmega α₂| ≤ |(α₁ : ℝ) - (α₂ : ℝ)| := by
  wlog hle : α₁ ≤ α₂ generalizing α₁ α₂
  · rw [abs_sub_comm (ageOmega α₁), abs_sub_comm (α₁ : ℝ)]
    exact this α₂ α₁ (le_of_not_ge hle)
  have hle' : (α₁ : ℝ) ≤ (α₂ : ℝ) := by exact_mod_cast hle
  rw [ageOmega_eq_min, ageOmega_eq_min, abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
  rcases le_or_gt (α₂ : ℝ) 1 with h₂ | h₂
  · rw [min_eq_left (coe_le_inv_of_le_one α₁.coe_nonneg (hle'.trans h₂)),
      min_eq_left (coe_le_inv_of_le_one α₂.coe_nonneg h₂),
      abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
  · have hinv₂ : (α₂ : ℝ)⁻¹ ≤ (α₂ : ℝ) := (inv_le_one_of_one_le₀ h₂.le).trans h₂.le
    rw [min_eq_right hinv₂]
    rcases le_or_gt (α₁ : ℝ) 1 with h₁ | h₁
    · rw [min_eq_left (coe_le_inv_of_le_one α₁.coe_nonneg h₁), abs_le]
      have hα₂_pos : 0 < (α₂ : ℝ) := lt_trans zero_lt_one h₂
      have h_amgm : (2 : ℝ) ≤ (α₂ : ℝ) + (α₂ : ℝ)⁻¹ := by
        calc (2 : ℝ) = (2 * (α₂ : ℝ)) / (α₂ : ℝ) := by field_simp
          _ ≤ ((α₂ : ℝ) ^ 2 + 1) / (α₂ : ℝ) := by gcongr; linarith [sq_nonneg ((α₂ : ℝ) - 1)]
          _ = (α₂ : ℝ) + (α₂ : ℝ)⁻¹ := by field_simp
      constructor <;> linarith
    · have hinv₁ : (α₁ : ℝ)⁻¹ ≤ (α₁ : ℝ) := (inv_le_one_of_one_le₀ h₁.le).trans h₁.le
      rw [min_eq_right hinv₁, abs_of_nonneg (sub_nonneg.mpr (by gcongr))]
      have hprod : 1 ≤ (α₁ : ℝ) * (α₂ : ℝ) := one_le_mul_of_one_le_of_one_le h₁.le h₂.le
      have hpos : 0 < (α₁ : ℝ) * (α₂ : ℝ) := by positivity
      calc (α₁ : ℝ)⁻¹ - (α₂ : ℝ)⁻¹ = ((α₂ : ℝ) - (α₁ : ℝ)) / ((α₁ : ℝ) * (α₂ : ℝ)) := by field_simp
        _ ≤ ((α₂ : ℝ) - (α₁ : ℝ)) / 1 := by gcongr
        _ = (α₂ : ℝ) - (α₁ : ℝ) := div_one _

/-- Compactified age distance $r(\alpha, \alpha') = \min(|\alpha - \alpha'|,
\omega(\alpha) + \omega(\alpha'))$ on $\mathbb{R}_+$. -/
def ageMetricDist (α α' : ℝ≥0) : ℝ := min |(α : ℝ) - (α' : ℝ)| (ageOmega α + ageOmega α')

/-- Definitional unfolding of `ageMetricDist`. -/
theorem ageMetricDist_def (α α' : ℝ≥0) :
    ageMetricDist α α' = min |(α : ℝ) - (α' : ℝ)| (ageOmega α + ageOmega α') := by rfl

@[simp, grind =] theorem ageMetricDist_self (α : ℝ≥0) : ageMetricDist α α = 0 := by
  rw [ageMetricDist_def, sub_self, abs_zero, min_eq_left]
  exact add_nonneg (ageOmega_nonneg α) (ageOmega_nonneg α)

private lemma ageOmega_le_coe (α : ℝ≥0) : ageOmega α ≤ (α : ℝ) := by
  rw [ageOmega_eq_min]; exact min_le_left _ _

@[simp, grind =] theorem ageMetricDist_zero_right (α : ℝ≥0) : ageMetricDist α 0 = ageOmega α := by
  rw [ageMetricDist_def, NNReal.coe_zero, sub_zero, ageOmega_zero, add_zero,
    abs_of_nonneg α.coe_nonneg, min_eq_right (ageOmega_le_coe α)]

@[simp, grind =] theorem ageMetricDist_zero_left (α : ℝ≥0) : ageMetricDist 0 α = ageOmega α := by
  rw [ageMetricDist_def, NNReal.coe_zero, zero_sub, abs_neg, ageOmega_zero, zero_add,
    abs_of_nonneg α.coe_nonneg, min_eq_right (ageOmega_le_coe α)]

/-- Symmetry of `ageMetricDist`. -/
theorem ageMetricDist_comm (α α' : ℝ≥0) : ageMetricDist α α' = ageMetricDist α' α := by
  rw [ageMetricDist_def, ageMetricDist_def, abs_sub_comm, add_comm (ageOmega α)]

/-- Nonnegativity of `ageMetricDist`. -/
theorem ageMetricDist_nonneg (α α' : ℝ≥0) : 0 ≤ ageMetricDist α α' :=
  le_min (abs_nonneg _) (add_nonneg (ageOmega_nonneg α) (ageOmega_nonneg α'))

/-- Uniform upper bound `ageMetricDist α α' ≤ 2`. -/
theorem ageMetricDist_le_two (α α' : ℝ≥0) : ageMetricDist α α' ≤ 2 :=
  (min_le_right _ _).trans (by linarith [ageOmega_le_one α, ageOmega_le_one α'])

/-- Separation of points for `ageMetricDist`. -/
theorem ageMetricDist_eq_zero_iff {α α' : ℝ≥0} : ageMetricDist α α' = 0 ↔ α = α' := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact ageMetricDist_self α⟩
  rw [ageMetricDist_def, min_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact NNReal.coe_injective (sub_eq_zero.mp (abs_eq_zero.mp h1))
  · have hω1 : ageOmega α = 0 := by linarith [ageOmega_nonneg α, ageOmega_nonneg α']
    have hω2 : ageOmega α' = 0 := by linarith [ageOmega_nonneg α, ageOmega_nonneg α']
    rw [ageOmega_eq_zero_iff.mp hω1, ageOmega_eq_zero_iff.mp hω2]

/-- Triangle inequality for `ageMetricDist`. -/
theorem ageMetricDist_triangle (α₁ α₂ α₃ : ℝ≥0) :
    ageMetricDist α₁ α₂ ≤ ageMetricDist α₁ α₃ + ageMetricDist α₂ α₃ := by
  have h13 : ageOmega α₁ ≤ ageOmega α₃ + |(α₁ : ℝ) - (α₃ : ℝ)| := by
    linarith [(abs_le.mp (abs_ageOmega_sub_le α₁ α₃)).2]
  have h23 : ageOmega α₂ ≤ ageOmega α₃ + |(α₂ : ℝ) - (α₃ : ℝ)| := by
    linarith [(abs_le.mp (abs_ageOmega_sub_le α₂ α₃)).2]
  have h_abs : |(α₁ : ℝ) - (α₂ : ℝ)| ≤ |(α₁ : ℝ) - (α₃ : ℝ)| + |(α₂ : ℝ) - (α₃ : ℝ)| := by
    rw [abs_sub_comm (α₂ : ℝ) (α₃ : ℝ)]; exact abs_sub_le (α₁ : ℝ) (α₃ : ℝ) (α₂ : ℝ)
  have hω₃ := ageOmega_nonneg α₃; rw [ageMetricDist_def, ageMetricDist_def, ageMetricDist_def]
  rcases le_total |(α₁ : ℝ) - (α₃ : ℝ)| (ageOmega α₁ + ageOmega α₃) with hA | hA <;>
    rcases le_total |(α₂ : ℝ) - (α₃ : ℝ)| (ageOmega α₂ + ageOmega α₃) with hB | hB
  · rw [min_eq_left hA, min_eq_left hB]; exact (min_le_left _ _).trans h_abs
  · rw [min_eq_left hA, min_eq_right hB]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hA, min_eq_left hB]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hA, min_eq_right hB]; exact (min_le_right _ _).trans (by linarith)

/-- The nonnegative reals `ℝ≥0` equipped with the compactified age metric `ageMetricDist`. -/
@[ext]
structure CompactAge where
  /-- Constructor wrapping a nonnegative real age. -/
  ofNNReal ::
  /-- Underlying nonnegative age. -/
  toNNReal : ℝ≥0

/-- Equivalence between `ℝ≥0` and `CompactAge`. -/
def compactAgeEquiv : ℝ≥0 ≃ CompactAge where
  toFun := CompactAge.ofNNReal
  invFun := CompactAge.toNNReal
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp]
theorem compactAgeEquiv_apply (α : ℝ≥0) : compactAgeEquiv α = CompactAge.ofNNReal α := by rfl

@[simp]
theorem compactAgeEquiv_symm_apply (a : CompactAge) : compactAgeEquiv.symm a = a.toNNReal := by rfl

@[simp]
theorem CompactAge.toNNReal_ofNNReal (α : ℝ≥0) : (CompactAge.ofNNReal α).toNNReal = α := by rfl

@[simp]
theorem CompactAge.ofNNReal_toNNReal (a : CompactAge) : CompactAge.ofNNReal a.toNNReal = a := by rfl

/-- Default age `0` in `CompactAge`. -/
instance : Inhabited CompactAge := ⟨CompactAge.ofNNReal 0⟩

/-- Compactified metric space structure on `CompactAge`. -/
instance : MetricSpace CompactAge where
  dist a b := ageMetricDist a.toNNReal b.toNNReal
  dist_self a := ageMetricDist_self a.toNNReal
  dist_comm a b := ageMetricDist_comm a.toNNReal b.toNNReal
  dist_triangle a b c := by
    rw [ageMetricDist_comm b.toNNReal c.toNNReal]; exact ageMetricDist_triangle _ _ _
  eq_of_dist_eq_zero h := CompactAge.ext (ageMetricDist_eq_zero_iff.mp h)

/-- Definitional formula for `dist` on `CompactAge`. -/
theorem compactAge_dist_def (a b : CompactAge) :
    dist a b = ageMetricDist a.toNNReal b.toNNReal := by rfl

/-- `CompactAge.ofNNReal` is 1-Lipschitz from `ℝ≥0` to `CompactAge`. -/
theorem lipschitzWith_ofNNReal_compactAge : LipschitzWith 1 CompactAge.ofNNReal := by
  intro α α'
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, compactAge_dist_def,
    CompactAge.toNNReal_ofNNReal, CompactAge.toNNReal_ofNNReal, ageMetricDist_def]
  exact ENNReal.ofReal_le_ofReal
    ((min_le_left _ _).trans (le_of_eq (Real.dist_eq (α : ℝ) (α' : ℝ)).symm))

/-- `CompactAge.ofNNReal` is continuous from the usual topology on `ℝ≥0` to `CompactAge`. -/
@[continuity, fun_prop] theorem continuous_ofNNReal_compactAge : Continuous CompactAge.ofNNReal :=
  lipschitzWith_ofNNReal_compactAge.continuous

private def compactAgeSurjReal (t : ℝ) : CompactAge :=
  if t ≤ 1 then CompactAge.ofNNReal (Real.toNNReal t)
  else CompactAge.ofNNReal (Real.toNNReal (2 - t)⁻¹)

private lemma compactAgeSurjReal_surjective :
    ∀ a : CompactAge, ∃ t ∈ Set.Icc (0 : ℝ) 2, compactAgeSurjReal t = a := by
  intro a; rcases le_or_gt (a.toNNReal : ℝ) 1 with h | h
  · exact ⟨(a.toNNReal : ℝ), ⟨a.toNNReal.coe_nonneg, by linarith⟩, by simp [compactAgeSurjReal, h]⟩
  · have hpos : 0 < (a.toNNReal : ℝ) := lt_trans zero_lt_one h
    have hinv_lt : (a.toNNReal : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    refine ⟨2 - (a.toNNReal : ℝ)⁻¹,
      ⟨by linarith [inv_pos.mpr hpos], by linarith [inv_pos.mpr hpos]⟩, ?_⟩
    have hnot1 : ¬ (2 - (a.toNNReal : ℝ)⁻¹ ≤ 1) := by linarith
    simp only [compactAgeSurjReal, hnot1, ↓reduceIte]; congr 1; apply NNReal.eq
    rw [Real.coe_toNNReal _ (by ring_nf; positivity)]; ring_nf; simp

private lemma continuousOn_compactAgeSurjReal :
    ContinuousOn compactAgeSurjReal (Set.Icc (0 : ℝ) 2) := by
  rw [(Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (continuous_ofNNReal_compactAge.comp continuous_real_toNNReal).continuousOn.congr
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  · let g : ℝ → CompactAge := fun t ↦ CompactAge.ofNNReal (Real.toNNReal (2 - t)⁻¹)
    have h_eq : Set.EqOn compactAgeSurjReal g (Set.Icc 1 2) := fun t ht ↦ by
      by_cases ht1 : t ≤ 1
      · have h1 : t = 1 := le_antisymm ht1 ht.1
        subst h1; simp [compactAgeSurjReal, g, show (2 - (1 : ℝ))⁻¹ = 1 by norm_num]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h ht1
    refine ContinuousOn.congr (fun t ht ↦ ?_) h_eq
    rcases lt_or_eq_of_le ht.2 with ht2 | rfl
    · exact ((continuous_ofNNReal_compactAge.continuousAt.comp
        continuous_real_toNNReal.continuousAt).comp
        ((continuousAt_const.sub continuousAt_id).inv₀ (by dsimp; linarith))).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]; intro ε hε; refine ⟨ε, hε, fun {s} hs hdist ↦ ?_⟩
      have h_le : dist (g s) (g 2) ≤ 2 - s := by
        rw [show g 2 = CompactAge.ofNNReal 0 by simp [g], compactAge_dist_def,
          CompactAge.toNNReal_ofNNReal, CompactAge.toNNReal_ofNNReal, ageMetricDist_zero_right]
        rcases lt_or_eq_of_le hs.2 with hs2 | rfl
        · have h_coe := Real.coe_toNNReal (2 - s)⁻¹ (inv_nonneg.mpr (by linarith))
          rw [ageOmega_eq_min]; exact (min_le_right _ _).trans (by rw [h_coe, inv_inv])
        · simp
      have : |s - 2| < ε := by simpa [Real.dist_eq] using hdist
      exact lt_of_le_of_lt h_le (by linarith [(abs_lt.mp this).1])

/-- `CompactAge` is a compact metric space. -/
instance : CompactSpace CompactAge := by
  rw [← isCompact_univ_iff, ← show compactAgeSurjReal '' Set.Icc (0 : ℝ) 2 = Set.univ from
    Set.ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ compactAgeSurjReal_surjective a⟩]
  exact isCompact_Icc.image_of_continuousOn continuousOn_compactAgeSurjReal

/-- `CompactAge` is a complete metric space. -/
instance : CompleteSpace CompactAge :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- `CompactAge` is separable. -/
instance : TopologicalSpace.SeparableSpace CompactAge :=
  compactAgeEquiv.surjective.denseRange.separableSpace continuous_ofNNReal_compactAge

/-- `CompactAge` is a Polish space. -/
instance : PolishSpace CompactAge := inferInstance

/-- Borel measurable space on `CompactAge`. -/
instance : MeasurableSpace CompactAge := borel CompactAge

/-- `CompactAge` carries its Borel $\sigma$-algebra. -/
instance : BorelSpace CompactAge := ⟨rfl⟩

/-! ### Topology & Borel Comparison -/

/-- Every open subset of `CompactAge` has an open preimage in `ℝ≥0`. -/
theorem isOpen_preimage_ofNNReal {U : Set CompactAge} (hU : IsOpen U) :
    IsOpen (CompactAge.ofNNReal ⁻¹' U) := hU.preimage continuous_ofNNReal_compactAge

/-- The standard topology on `ℝ≥0` is finer than the topology induced by `CompactAge`. -/
theorem topologicalSpace_nnreal_le_induced_compactAge :
    (inferInstance : TopologicalSpace ℝ≥0) ≤
      TopologicalSpace.induced CompactAge.ofNNReal inferInstance :=
  continuous_iff_le_induced.mp continuous_ofNNReal_compactAge

/-- The Borel $\sigma$-algebra of `CompactAge` pulls back along `CompactAge.ofNNReal` to the
standard Borel $\sigma$-algebra on `ℝ≥0`. -/
theorem borel_compactAge_comap_eq :
    MeasurableSpace.comap CompactAge.ofNNReal (borel CompactAge) =
      (inferInstance : MeasurableSpace ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    exact continuous_ofNNReal_compactAge.borel_measurable.comap_le
  · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ici]
    refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨c, rfl⟩
    refine ⟨CompactAge.ofNNReal '' Set.Ici c, ?_, Set.preimage_image_eq _ compactAgeEquiv.injective⟩
    by_cases hc : c = 0
    · subst hc; rw [show Set.Ici (0 : ℝ≥0) = Set.univ from Set.ext fun _ ↦ by simp,
        Set.image_univ_of_surjective (f := CompactAge.ofNNReal) compactAgeEquiv.surjective]
      exact MeasurableSet.univ
    · rw [show Set.Ici c = ⋃ k : ℕ, Set.Icc c (c + k) from Set.ext fun x ↦ by
        simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
        exact ⟨fun hcx ↦ ⟨Nat.ceil (x : ℝ), hcx,
          (show x ≤ (Nat.ceil (x : ℝ) : ℝ≥0) by exact_mod_cast Nat.le_ceil (x : ℝ)).trans
            le_add_self⟩, fun ⟨_, hcx, _⟩ ↦ hcx⟩, Set.image_iUnion]
      exact MeasurableSet.iUnion fun k ↦
        (isCompact_Icc.image continuous_ofNNReal_compactAge).isClosed.measurableSet

/-- Borel measurability of `CompactAge.ofNNReal`. -/
@[fun_prop] theorem measurable_ofNNReal_compactAge : Measurable CompactAge.ofNNReal :=
  continuous_ofNNReal_compactAge.measurable

/-- Borel measurability of `CompactAge.toNNReal`. -/
@[fun_prop] theorem measurable_toNNReal_compactAge : Measurable CompactAge.toNNReal := by
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap CompactAge.ofNNReal (borel CompactAge)] s := by
    rwa [borel_compactAge_comap_eq]
  rcases hs' with ⟨t, ht, rfl⟩
  rw [show CompactAge.toNNReal ⁻¹' (CompactAge.ofNNReal ⁻¹' t) = t from Set.ext fun _ ↦ by simp]
  exact ht

/-- Borel isomorphism between `ℝ≥0` and `CompactAge`. -/
def measurableEquivCompactAge : ℝ≥0 ≃ᵐ CompactAge where
  toEquiv := compactAgeEquiv
  measurable_toFun := measurable_ofNNReal_compactAge
  measurable_invFun := measurable_toNNReal_compactAge

@[simp]
theorem measurableEquivCompactAge_apply (α : ℝ≥0) :
    measurableEquivCompactAge α = CompactAge.ofNNReal α := by rfl

@[simp]
theorem measurableEquivCompactAge_symm_apply (a : CompactAge) :
    measurableEquivCompactAge.symm a = a.toNNReal := by rfl

/-- Characterization of continuous real-valued functions on `CompactAge` as bounded continuous
functions on `ℝ≥0` satisfying $\lim_{\alpha \to \infty} u(\alpha) = u(0)$. -/
theorem continuous_compactAge_iff {u : ℝ≥0 → ℝ} :
    Continuous (fun a : CompactAge ↦ u a.toNNReal) ↔
      Continuous u ∧ (∃ C, ∀ α, |u α| ≤ C) ∧ Filter.Tendsto u Filter.atTop (𝓝 (u 0)) := by
  constructor
  · intro hc
    refine ⟨hc.comp continuous_ofNNReal_compactAge, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
      exact ⟨C, fun α ↦ hC (u α) ⟨CompactAge.ofNNReal α, rfl⟩⟩
    · have h_tend : Filter.Tendsto CompactAge.ofNNReal Filter.atTop
          (𝓝 (CompactAge.ofNNReal 0)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp tendsto_ageOmega_atTop) ε hε] with α hα
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ageOmega_nonneg α)] at hα
        simpa [compactAge_dist_def] using hα
      exact hc.continuousAt.tendsto.comp h_tend
  · rintro ⟨hcont, _, hlim⟩
    rw [continuous_iff_continuousAt]
    intro a
    by_cases h0 : a.toNNReal = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₀, hδ₀, hu₀⟩ := (Metric.continuousAt_iff.mp hcont.continuousAt) ε hε
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
      let M' : ℝ := max (M : ℝ) 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨min δ₀ M'⁻¹, lt_min hδ₀ (inv_pos.mpr hM'), fun {b} hb ↦ ?_⟩
      have h_lt : ageOmega b.toNNReal < min δ₀ M'⁻¹ := by simpa [compactAge_dist_def, h0] using hb
      rw [show u a.toNNReal = u 0 by rw [h0]]
      rcases le_or_gt (b.toNNReal : ℝ) 1 with hb1 | hb1
      · have h_om : ageOmega b.toNNReal = (b.toNNReal : ℝ) := by
          rw [ageOmega_eq_min, min_eq_left (coe_le_inv_of_le_one b.toNNReal.coe_nonneg hb1)]
        have h_dist0 : dist b.toNNReal 0 < δ₀ := by
          have : (b.toNNReal : ℝ) < δ₀ := by linarith [h_lt, min_le_left δ₀ M'⁻¹]
          simpa [NNReal.dist_eq, abs_of_nonneg b.toNNReal.coe_nonneg] using this
        simpa [Real.dist_eq] using hu₀ h_dist0
      · have h_om : ageOmega b.toNNReal = (b.toNNReal : ℝ)⁻¹ := by
          rw [ageOmega_eq_min, min_eq_right ((inv_le_one_of_one_le₀ hb1.le).trans hb1.le)]
        have h_M'_lt : M' < (b.toNNReal : ℝ) := (inv_lt_inv₀ (lt_trans zero_lt_one hb1) hM').mp
          (by linarith [h_lt, min_le_right δ₀ M'⁻¹])
        simpa [Real.dist_eq] using hM b.toNNReal
          (by exact_mod_cast (le_max_left (M : ℝ) 1).trans h_M'_lt.le)
    · have ha_pos : 0 < a.toNNReal := pos_iff_ne_zero.mpr h0
      have hω_pos : 0 < ageOmega a.toNNReal := by
        rw [ageOmega_of_pos ha_pos]
        exact lt_min (NNReal.coe_pos.mpr ha_pos) (inv_pos.mpr (NNReal.coe_pos.mpr ha_pos))
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hu_a⟩ :=
        Metric.continuousAt_iff.mp (hcont.continuousAt (x := a.toNNReal)) ε hε
      refine ⟨min δ₁ (ageOmega a.toNNReal), lt_min hδ₁ hω_pos, fun {b} hb ↦ ?_⟩
      have h_dist : min |(b.toNNReal : ℝ) - (a.toNNReal : ℝ)|
          (ageOmega b.toNNReal + ageOmega a.toNNReal) < min δ₁ (ageOmega a.toNNReal) := by
        simpa [compactAge_dist_def, ageMetricDist_def] using hb
      have h_lt_om := lt_of_lt_of_le h_dist (min_le_right _ _)
      have h_min_eq : min |(b.toNNReal : ℝ) - (a.toNNReal : ℝ)|
          (ageOmega b.toNNReal + ageOmega a.toNNReal) = |(b.toNNReal : ℝ) - (a.toNNReal : ℝ)| := by
        rcases min_cases |(b.toNNReal : ℝ) - (a.toNNReal : ℝ)|
            (ageOmega b.toNNReal + ageOmega a.toNNReal) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso; linarith [ageOmega_nonneg b.toNNReal]
      simpa [Real.dist_eq] using hu_a (by
        rw [NNReal.dist_eq]; exact lt_of_lt_of_le (h_min_eq ▸ h_dist) (min_le_left _ _))

/-- Equivalence between `C(CompactAge, ℝ)` and bounded continuous functions on `ℝ≥0` whose
limit at infinity equals their value at `0`. -/
def compactAgeContinuousEquiv :
    C(CompactAge, ℝ) ≃ { u : ℝ≥0 →ᵇ ℝ // Filter.Tendsto u Filter.atTop (𝓝 (u 0)) } where
  toFun f :=
    ⟨{ toFun := fun α ↦ f (CompactAge.ofNNReal α)
       continuous_toFun := f.continuous.comp continuous_ofNNReal_compactAge
       map_bounded' := by
         obtain ⟨C, hC⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
         refine ⟨2 * C, fun α β ↦ ?_⟩
         have hα : |f (CompactAge.ofNNReal α)| ≤ C := by
           simpa [Real.norm_eq_abs] using hC _ ⟨CompactAge.ofNNReal α, rfl⟩
         have hβ : |f (CompactAge.ofNNReal β)| ≤ C := by
           simpa [Real.norm_eq_abs] using hC _ ⟨CompactAge.ofNNReal β, rfl⟩
         rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith) },
     (continuous_compactAge_iff.mp f.continuous).2.2⟩
  invFun u :=
    ⟨fun a ↦ u.1 a.toNNReal, by
      obtain ⟨C, hC⟩ := u.1.bounded
      refine continuous_compactAge_iff.mpr ⟨u.1.continuous, ⟨C + |u.1 0|, fun α ↦ ?_⟩, u.2⟩
      have h1 : |u.1 α - u.1 0| ≤ C := by simpa [Real.dist_eq] using hC α 0
      have h2 := abs_sub_le (u.1 α) (u.1 0) 0; simp only [sub_zero] at h2; linarith⟩
  left_inv f := by ext a; rfl
  right_inv u := Subtype.ext (BoundedContinuousFunction.ext fun α ↦ rfl)

@[simp] theorem compactAgeContinuousEquiv_apply (f : C(CompactAge, ℝ)) (α : ℝ≥0) :
    (compactAgeContinuousEquiv f).1 α = f (CompactAge.ofNNReal α) := by rfl

@[simp] theorem compactAgeContinuousEquiv_symm_apply
    (u : { u : ℝ≥0 →ᵇ ℝ // Filter.Tendsto u Filter.atTop (𝓝 (u 0)) }) (a : CompactAge) :
    compactAgeContinuousEquiv.symm u a = u.1 a.toNNReal := by rfl

end

end Papers.arxiv_2112_04992
