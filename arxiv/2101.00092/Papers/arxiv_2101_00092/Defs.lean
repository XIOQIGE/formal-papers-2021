module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Zhang, Honggang Li, Maoming Jin,
   Zongbing Lin, "Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces",
   arXiv:2101.00092 (v1), https://arxiv.org/abs/2101.00092. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Fuzzy Rate Analysis of Operators

This module defines the fuzzy rate of a self-map `B : X → X` relative to a family of membership
functions `FSet : Set (X → unitInterval)` at a point `y : X`, both in extended nonnegative reals
`ℝ≥0∞` (`fuzzyRate`) and as a guarded finite real number (`HasFuzzyRate`, `fuzzyRateReal`), along
with the notion of a quasi-fixed point (`IsQuasiFixedPt`).

## Main declarations

- `Papers.arxiv_2101_00092.fuzzyRate`: extended fuzzy rate in `ℝ≥0∞`.
- `Papers.arxiv_2101_00092.HasFuzzyRate`: nonemptiness, strict denominator positivity, and
  finiteness predicate ensuring well-defined finite fuzzy rates.
- `Papers.arxiv_2101_00092.fuzzyRateReal`: finite real-valued fuzzy rate with `sSup` bridge.
- `Papers.arxiv_2101_00092.IsQuasiFixedPt`: quasi-fixed point of `B` with respect to `F`.

## Source correspondence

Formalizes Definitions 3.1 and 4.2 of `main.tex`
(`arXiv:2101.00092v1`):

- Definition 3.1 (`main.tex:207-213`): `fuzzyRate`, `HasFuzzyRate`, `fuzzyRateReal`.
- Definition 4.2 (`main.tex:516-519`): `IsQuasiFixedPt`.

See `README.md` (`## Formalization Notes`) for full details on refuted and repaired claims.
-/

public section

namespace Papers.arxiv_2101_00092

open unitInterval
open scoped ENNReal

section FuzzyRate

variable {X : Type*}

/-- Extended fuzzy rate of an operator `B : X → X` at `y : X` on a family of membership
functions `FSet : Set (X → unitInterval)`, defined in `ℝ≥0∞` as
`⨆ F ∈ FSet, ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ)`. -/
noncomputable def fuzzyRate (B : X → X) (FSet : Set (X → unitInterval)) (y : X) : ℝ≥0∞ :=
  ⨆ F ∈ FSet, ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ)

/-- Definitional unfolding of `fuzzyRate`. -/
lemma fuzzyRate_def (B : X → X) (FSet : Set (X → unitInterval)) (y : X) :
    fuzzyRate B FSet y =
      ⨆ F ∈ FSet, ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) := by
  unfold fuzzyRate
  rfl

/-- Any member `F ∈ FSet` bounds `fuzzyRate B FSet y` from below by its membership ratio. -/
theorem ratio_le_fuzzyRate {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    {F : X → unitInterval} (hF : F ∈ FSet) :
    ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ≤ fuzzyRate B FSet y := by
  rw [fuzzyRate_def]
  exact le_iSup₂ (f := fun G (_ : G ∈ FSet) ↦
    ENNReal.ofReal (G (B y) : ℝ) / ENNReal.ofReal (G y : ℝ)) F hF

/-- Characterization of upper bounds on `fuzzyRate B FSet y`. -/
theorem fuzzyRate_le_iff {B : X → X} {FSet : Set (X → unitInterval)} {y : X} {c : ℝ≥0∞} :
    fuzzyRate B FSet y ≤ c ↔
      ∀ F ∈ FSet, ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ≤ c := by
  rw [fuzzyRate_def]
  exact iSup₂_le_iff

/-- Upper bound for `fuzzyRate B FSet y` from pointwise bounds on all `F ∈ FSet`. -/
theorem fuzzyRate_le {B : X → X} {FSet : Set (X → unitInterval)} {y : X} {c : ℝ≥0∞}
    (hc : ∀ F ∈ FSet, ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ≤ c) :
    fuzzyRate B FSet y ≤ c :=
  fuzzyRate_le_iff.mpr hc

/-- If some `F ∈ FSet` has `0 < F (B y)`, then `0 < fuzzyRate B FSet y`. -/
theorem fuzzyRate_pos_of_mem_pos {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    {F : X → unitInterval} (hF : F ∈ FSet) (hpos : 0 < F (B y)) :
    0 < fuzzyRate B FSet y := by
  have hnum : ENNReal.ofReal (F (B y) : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (unitInterval.coe_pos.mpr hpos)
  have hdiv : 0 < ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) :=
    ENNReal.div_pos hnum ENNReal.ofReal_ne_top
  exact lt_of_lt_of_le hdiv (ratio_le_fuzzyRate hF)

/-- Existence and finiteness predicate for the fuzzy rate of `B` at `y` on `FSet`: `FSet` is
nonempty, every `F ∈ FSet` is strictly positive at `y`, and `fuzzyRate B FSet y < ⊤`. -/
def HasFuzzyRate (B : X → X) (FSet : Set (X → unitInterval)) (y : X) : Prop :=
  FSet.Nonempty ∧ (∀ F ∈ FSet, 0 < F y) ∧ fuzzyRate B FSet y < ⊤

/-- Definitional unfolding of `HasFuzzyRate`. -/
lemma hasFuzzyRate_def (B : X → X) (FSet : Set (X → unitInterval)) (y : X) :
    HasFuzzyRate B FSet y ↔
      FSet.Nonempty ∧ (∀ F ∈ FSet, 0 < F y) ∧ fuzzyRate B FSet y < ⊤ :=
  Iff.rfl

/-- Characterization of `HasFuzzyRate`. -/
@[simp]
lemma hasFuzzyRate_iff {B : X → X} {FSet : Set (X → unitInterval)} {y : X} :
    HasFuzzyRate B FSet y ↔
      FSet.Nonempty ∧ (∀ F ∈ FSet, 0 < F y) ∧ fuzzyRate B FSet y < ⊤ :=
  Iff.rfl

/-- Extracting nonemptiness of `FSet` from `HasFuzzyRate`. -/
lemma HasFuzzyRate.nonempty {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) : FSet.Nonempty :=
  h.1

/-- Extracting strict positivity at `y` from `HasFuzzyRate`. -/
lemma HasFuzzyRate.pos {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {F : X → unitInterval} (hF : F ∈ FSet) : 0 < F y :=
  h.2.1 F hF

/-- Extracting nonzero denominator at `y` from `HasFuzzyRate`. -/
lemma HasFuzzyRate.ne_zero {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {F : X → unitInterval} (hF : F ∈ FSet) : (F y : ℝ) ≠ 0 :=
  ((unitInterval.coe_pos).mpr (h.pos hF)).ne'

/-- Extracting finiteness in `ℝ≥0∞` from `HasFuzzyRate`. -/
lemma HasFuzzyRate.lt_top {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) : fuzzyRate B FSet y < ⊤ :=
  h.2.2

/-- Extracting `≠ ⊤` from `HasFuzzyRate`. -/
lemma HasFuzzyRate.ne_top {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) : fuzzyRate B FSet y ≠ ⊤ :=
  h.lt_top.ne

/-- Construct `HasFuzzyRate` from a uniform finite real upper bound `M`. -/
theorem hasFuzzyRate_of_le {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (hne : FSet.Nonempty) (hpos : ∀ F ∈ FSet, 0 < F y) {M : ℝ}
    (hM : ∀ F ∈ FSet, (F (B y) : ℝ) / (F y : ℝ) ≤ M) :
    HasFuzzyRate B FSet y := by
  refine ⟨hne, hpos, lt_of_le_of_lt (b := ENNReal.ofReal M) (fuzzyRate_le fun F hF ↦ ?_)
    ENNReal.ofReal_lt_top⟩
  have hFy : 0 < (F y : ℝ) := (unitInterval.coe_pos).mpr (hpos F hF)
  rw [← ENNReal.ofReal_div_of_pos hFy]
  exact ENNReal.ofReal_le_ofReal (hM F hF)

/-- Real-valued fuzzy rate `(fuzzyRate B FSet y).toReal`, meaningful under `HasFuzzyRate`. -/
noncomputable def fuzzyRateReal (B : X → X) (FSet : Set (X → unitInterval)) (y : X) : ℝ :=
  (fuzzyRate B FSet y).toReal

/-- Definitional unfolding of `fuzzyRateReal`. -/
lemma fuzzyRateReal_def (B : X → X) (FSet : Set (X → unitInterval)) (y : X) :
    fuzzyRateReal B FSet y = (fuzzyRate B FSet y).toReal := by
  unfold fuzzyRateReal
  rfl

/-- `fuzzyRateReal` is always nonnegative. -/
lemma fuzzyRateReal_nonneg (B : X → X) (FSet : Set (X → unitInterval)) (y : X) :
    0 ≤ fuzzyRateReal B FSet y := by
  rw [fuzzyRateReal_def]
  exact ENNReal.toReal_nonneg

/-- Under `HasFuzzyRate`, `ENNReal.ofReal` recovers `fuzzyRate` from `fuzzyRateReal`. -/
theorem HasFuzzyRate.ofReal_fuzzyRateReal {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) :
    ENNReal.ofReal (fuzzyRateReal B FSet y) = fuzzyRate B FSet y := by
  rw [fuzzyRateReal_def, ENNReal.ofReal_toReal h.ne_top]

/-- Under `HasFuzzyRate`, each membership ratio is bounded above by `fuzzyRateReal B FSet y`. -/
theorem HasFuzzyRate.ratio_le_fuzzyRateReal {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {F : X → unitInterval} (hF : F ∈ FSet) :
    (F (B y) : ℝ) / (F y : ℝ) ≤ fuzzyRateReal B FSet y := by
  have hFy : 0 < (F y : ℝ) := (unitInterval.coe_pos).mpr (h.pos hF)
  have hratio : ENNReal.ofReal ((F (B y) : ℝ) / (F y : ℝ)) ≤ fuzzyRate B FSet y := by
    rw [ENNReal.ofReal_div_of_pos hFy]
    exact ratio_le_fuzzyRate hF
  rw [fuzzyRateReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal h.ne_top).mp hratio

/-- Under `HasFuzzyRate`, the image of membership ratios is bounded above in `ℝ`. -/
theorem HasFuzzyRate.bddAbove {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) :
    BddAbove ((fun F : X → unitInterval ↦ (F (B y) : ℝ) / (F y : ℝ)) '' FSet) := by
  refine ⟨fuzzyRateReal B FSet y, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact h.ratio_le_fuzzyRateReal hF

/-- Under `HasFuzzyRate`, any uniform real upper bound on all membership ratios bounds
`fuzzyRateReal B FSet y` from above. -/
theorem HasFuzzyRate.fuzzyRateReal_le {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ F ∈ FSet, (F (B y) : ℝ) / (F y : ℝ) ≤ c) :
    fuzzyRateReal B FSet y ≤ c := by
  rw [fuzzyRateReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hc (fuzzyRate_le fun F hF ↦ ?_)
  have hFy : 0 < (F y : ℝ) := (unitInterval.coe_pos).mpr (h.pos hF)
  rw [← ENNReal.ofReal_div_of_pos hFy]
  exact ENNReal.ofReal_le_ofReal (hbound F hF)

/-- Under `HasFuzzyRate`, characterization of `fuzzyRateReal B FSet y ≤ c` for `0 ≤ c`. -/
theorem HasFuzzyRate.fuzzyRateReal_le_iff {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {c : ℝ} (hc : 0 ≤ c) :
    fuzzyRateReal B FSet y ≤ c ↔ ∀ F ∈ FSet, (F (B y) : ℝ) / (F y : ℝ) ≤ c :=
  ⟨fun hle _ hF ↦ (h.ratio_le_fuzzyRateReal hF).trans hle, h.fuzzyRateReal_le hc⟩

/-- Under `HasFuzzyRate`, `fuzzyRateReal B FSet y` equals the real `sSup` of the ratios
`F (B y) / F y` over `F ∈ FSet`. -/
theorem HasFuzzyRate.fuzzyRateReal_eq_sSup {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) :
    fuzzyRateReal B FSet y =
      sSup ((fun F : X → unitInterval ↦ (F (B y) : ℝ) / (F y : ℝ)) '' FSet) := by
  have hne : ((fun F : X → unitInterval ↦ (F (B y) : ℝ) / (F y : ℝ)) '' FSet).Nonempty :=
    h.nonempty.image _
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ h.ratio_le_fuzzyRateReal hF)
  obtain ⟨F₀, hF₀⟩ := h.nonempty
  have hsSup_nonneg :
      0 ≤ sSup ((fun F : X → unitInterval ↦ (F (B y) : ℝ) / (F y : ℝ)) '' FSet) :=
    le_trans (div_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))
      (le_csSup h.bddAbove ⟨F₀, hF₀, rfl⟩)
  exact h.fuzzyRateReal_le hsSup_nonneg fun F hF ↦ le_csSup h.bddAbove ⟨F, hF, rfl⟩

/-- Under `HasFuzzyRate`, if some `F ∈ FSet` has `0 < F (B y)`, then `0 < fuzzyRateReal B FSet y`.
-/
theorem HasFuzzyRate.fuzzyRateReal_pos_of_mem_pos {B : X → X} {FSet : Set (X → unitInterval)}
    {y : X} (h : HasFuzzyRate B FSet y) {F : X → unitInterval} (hF : F ∈ FSet)
    (hpos : 0 < F (B y)) : 0 < fuzzyRateReal B FSet y := by
  rw [fuzzyRateReal_def]
  exact ENNReal.toReal_pos (fuzzyRate_pos_of_mem_pos hF hpos).ne' h.ne_top

/-- `fuzzyRate` depends only on the value `B y`. -/
theorem fuzzyRate_congr {B₁ B₂ : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : B₁ y = B₂ y) : fuzzyRate B₁ FSet y = fuzzyRate B₂ FSet y := by
  simp only [fuzzyRate_def, h]

/-- `fuzzyRateReal` depends only on the value `B y`. -/
theorem fuzzyRateReal_congr {B₁ B₂ : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : B₁ y = B₂ y) : fuzzyRateReal B₁ FSet y = fuzzyRateReal B₂ FSet y := by
  simp only [fuzzyRateReal_def, fuzzyRate_congr h]

/-- `HasFuzzyRate` depends only on the value `B y`. -/
theorem hasFuzzyRate_congr {B₁ B₂ : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : B₁ y = B₂ y) : HasFuzzyRate B₁ FSet y ↔ HasFuzzyRate B₂ FSet y := by
  simp only [hasFuzzyRate_def, fuzzyRate_congr h]

/-- Extended fuzzy rate on a singleton family `{F}` equals the single membership ratio. -/
@[simp]
theorem fuzzyRate_singleton (B : X → X) (F : X → unitInterval) (y : X) :
    fuzzyRate B ({F} : Set (X → unitInterval)) y =
      ENNReal.ofReal (F (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) :=
  le_antisymm (fuzzyRate_le fun _ hG ↦ by rw [Set.mem_singleton_iff.mp hG])
    (ratio_le_fuzzyRate (Set.mem_singleton F))

/-- A singleton family `{F}` has a finite fuzzy rate at `y` whenever `0 < F y`. -/
theorem hasFuzzyRate_singleton {B : X → X} {F : X → unitInterval} {y : X} (hpos : 0 < F y) :
    HasFuzzyRate B ({F} : Set (X → unitInterval)) y :=
  hasFuzzyRate_of_le (Set.singleton_nonempty F)
    (fun _ hG ↦ by rw [Set.mem_singleton_iff.mp hG]; exact hpos)
    (M := (F (B y) : ℝ) / (F y : ℝ)) (fun _ hG ↦ by rw [Set.mem_singleton_iff.mp hG])

/-- Real fuzzy rate on a singleton family `{F}` with `0 < F y` equals `F (B y) / F y`. -/
theorem fuzzyRateReal_singleton {B : X → X} {F : X → unitInterval} {y : X} (hpos : 0 < F y) :
    fuzzyRateReal B ({F} : Set (X → unitInterval)) y = (F (B y) : ℝ) / (F y : ℝ) := by
  have hFy : 0 < (F y : ℝ) := unitInterval.coe_pos.mpr hpos
  rw [fuzzyRateReal_def, fuzzyRate_singleton, ← ENNReal.ofReal_div_of_pos hFy,
    ENNReal.toReal_ofReal (div_nonneg (unitInterval.nonneg _) hFy.le)]

/-- Under `HasFuzzyRate`, any strict lower bound `r < fuzzyRateReal B FSet y` is witnessed by some
`F ∈ FSet`. -/
theorem HasFuzzyRate.exists_ratio_gt {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) {r : ℝ} (hr : r < fuzzyRateReal B FSet y) :
    ∃ F ∈ FSet, r < (F (B y) : ℝ) / (F y : ℝ) := by
  by_contra! hle
  rcases lt_or_ge r 0 with hr0 | hr0
  · obtain ⟨F₀, hF₀⟩ := h.nonempty
    have h0 : 0 ≤ (F₀ (B y) : ℝ) / (F₀ y : ℝ) :=
      div_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _)
    exact absurd (hle F₀ hF₀) (not_le_of_gt (hr0.trans_le h0))
  · exact not_le_of_gt hr (h.fuzzyRateReal_le hr0 hle)

end FuzzyRate

section QuasiFixedPt

variable {X : Type*}

/-- A point `y : X` is a quasi-fixed point of `B : X → X` with respect to `F : X → unitInterval`
when `F (B y) = F y`. -/
def IsQuasiFixedPt (B : X → X) (F : X → unitInterval) (y : X) : Prop :=
  F (B y) = F y

/-- Definitional unfolding of `IsQuasiFixedPt`. -/
lemma isQuasiFixedPt_def (B : X → X) (F : X → unitInterval) (y : X) :
    IsQuasiFixedPt B F y ↔ F (B y) = F y :=
  Iff.rfl

/-- Pointwise characterization of `IsQuasiFixedPt`. -/
@[simp, grind =]
lemma isQuasiFixedPt_iff {B : X → X} {F : X → unitInterval} {y : X} :
    IsQuasiFixedPt B F y ↔ F (B y) = F y :=
  Iff.rfl

/-- Every fixed point of `B` is a quasi-fixed point with respect to any membership function `F`. -/
theorem isQuasiFixedPt_of_isFixedPt {B : X → X} {F : X → unitInterval} {y : X}
    (h : Function.IsFixedPt B y) : IsQuasiFixedPt B F y :=
  congrArg F h.eq

/-- Every point `y : X` is a quasi-fixed point of any operator `B` with respect to a constant
membership function. -/
theorem exists_isQuasiFixedPt (B : X → X) (y : X) :
    ∃ F : X → unitInterval, IsQuasiFixedPt B F y :=
  ⟨fun _ ↦ 1, rfl⟩

end QuasiFixedPt

end Papers.arxiv_2101_00092
