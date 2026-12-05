module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Trillet, Pierre Duysinx, Eduardo
   Fernández, "Analytical relationships for imposing minimum length scale in the robust Topology
   Optimization formulation", arXiv:2101.08605, https://arxiv.org/abs/2101.08605. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Three-Field Density Filter and Smoothed Heaviside Projection

Formalizes Section 2 (`sec:2`) of Denis Trillet, Pierre Duysinx, and Eduardo Fernández,
*Note on the minimum length scale and its defining parameters* (`arXiv:2101.08605`),
defining the linearly decaying cone weighting function, the discrete density filter, the
smoothed Heaviside projection, and the resulting eroded, intermediate, and dilated design
fields.

## Main declarations

- `hatWeight`: linearly decaying cone weight `max 0 (1 - ‖x - y‖ / r)` (Eq. 2).
- `densityFilter`: discrete volume-weighted density filter (Eq. 1).
- `smoothedHeaviside`: smoothed Heaviside projection with steepness `β` and threshold `η`
  (corrected sum form of Eq. 3).
- `threeFieldProjection`: triple `(ρ_ero, ρ_int, ρ_dil)` of projected fields.
- `threeFieldProjection_ordered`: pointwise ordering `ρ_ero ≤ ρ_int ≤ ρ_dil` for
  `0 < η_dil < η_int < η_ero < 1` and `0 < β`.
- `tendsto_smoothedHeaviside_of_lt` / `tendsto_smoothedHeaviside_of_gt`: sharp Heaviside
  step limit as `β → +∞`.
- `printedHeavisideProduct_counterexample`: refutation of the printed product formula in
  Eq. (3) and Eq. (18) of `Article.tex`.

## Source correspondence

- `Eq:HatFilter` (`Article.tex:134`): `densityFilter`, `densityFilter_mem_Icc`,
  `densityFilter_const`, `densityFilter_mono`.
- `Eq:Weighting_funtion` (`Article.tex:141`): `hatWeight`, `hatWeight_nonneg`,
  `hatWeight_self`.
- `Eq:Heaviside` (`Article.tex:150`): `smoothedHeaviside`, `smoothedHeaviside_zero`,
  `smoothedHeaviside_one`, `smoothedHeaviside_mem_Icc`, `smoothedHeaviside_strictMono`,
  `smoothedHeaviside_symm`.

## Formalization notes

- In `Article.tex:151` (`Eq:Heaviside`) and `Article.tex:660` (`Eq:Heaviside_varepsilon`),
  the numerator and denominator are printed with multiplication instead of addition; see
  `printedHeavisideProduct_counterexample`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2101_08605

noncomputable section

/-! ### Linearly decaying density filter weights (Eq. 2) -/

/-- Linearly decaying hat weight `max 0 (1 - ‖x - y‖ / r)` of radius `r` between element
centroids `x` and `y` in a normed space (Eq. 2 of `arXiv:2101.08605`). -/
@[expose]
def hatWeight {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x y : E) : ℝ :=
  max 0 (1 - ‖x - y‖ / r)

lemma hatWeight_def {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x y : E) :
    hatWeight r x y = max 0 (1 - ‖x - y‖ / r) :=
  rfl

@[simp]
lemma hatWeight_nonneg {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x y : E) :
    0 ≤ hatWeight r x y :=
  le_max_left 0 _

@[simp]
lemma hatWeight_self {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    hatWeight r x x = 1 := by
  simp [hatWeight]

lemma hatWeight_le_one {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (x y : E) :
    hatWeight r x y ≤ 1 := by
  rw [hatWeight_def]
  refine max_le zero_le_one ?_
  have hdiv : 0 ≤ ‖x - y‖ / r := div_nonneg (norm_nonneg _) hr.le
  linarith

lemma hatWeight_symm {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x y : E) :
    hatWeight r x y = hatWeight r y x := by
  simp [hatWeight_def, norm_sub_rev]

lemma hatWeight_eq_zero_of_le {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {x y : E} (h : r ≤ ‖x - y‖) :
    hatWeight r x y = 0 := by
  rw [hatWeight_def, max_eq_left_iff]
  have h1 : 1 ≤ ‖x - y‖ / r := (one_le_div hr).2 h
  linarith

/-! ### Discrete density filter (Eq. 1) -/

/-- Discrete volume-weighted density filter mapping element densities `ρ : ι → ℝ` to
filtered densities `ρ̃ : ι → ℝ` (Eq. 1 of `arXiv:2101.08605`). -/
@[expose]
def densityFilter {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) (vol : ι → ℝ) (ρ : ι → ℝ) (i : ι) : ℝ :=
  (∑ j : ι, ρ j * vol j * hatWeight r (x i) (x j)) /
    (∑ j : ι, vol j * hatWeight r (x i) (x j))

lemma densityFilter_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) (vol : ι → ℝ) (ρ : ι → ℝ) (i : ι) :
    densityFilter r x vol ρ i =
      (∑ j : ι, ρ j * vol j * hatWeight r (x i) (x j)) /
        (∑ j : ι, vol j * hatWeight r (x i) (x j)) :=
  rfl

lemma densityFilter_denom_pos {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol : ι → ℝ} (hvol : ∀ j, 0 < vol j) (i : ι) :
    0 < ∑ j : ι, vol j * hatWeight r (x i) (x j) := by
  refine lt_of_lt_of_le (hvol i) ?_
  have hterm : vol i = vol i * hatWeight r (x i) (x i) := by simp
  rw [hterm]
  exact Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hvol j).le (hatWeight_nonneg r (x i) (x j)))
    (Finset.mem_univ i)

lemma densityFilter_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol ρ : ι → ℝ}
    (hvol : ∀ j, 0 < vol j) (hρ : ∀ j, 0 ≤ ρ j) (i : ι) :
    0 ≤ densityFilter r x vol ρ i := by
  rw [densityFilter_apply]
  refine div_nonneg ?_ (densityFilter_denom_pos r x hvol i).le
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hρ j) (hvol j).le) (hatWeight_nonneg r (x i) (x j))

lemma densityFilter_le_one {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol ρ : ι → ℝ}
    (hvol : ∀ j, 0 < vol j) (hρ : ∀ j, ρ j ≤ 1) (i : ι) :
    densityFilter r x vol ρ i ≤ 1 := by
  rw [densityFilter_apply, div_le_one (densityFilter_denom_pos r x hvol i)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hw := mul_nonneg (hvol j).le (hatWeight_nonneg r (x i) (x j))
  calc
    ρ j * vol j * hatWeight r (x i) (x j)
        = ρ j * (vol j * hatWeight r (x i) (x j)) := by ring
    _ ≤ 1 * (vol j * hatWeight r (x i) (x j)) :=
        mul_le_mul_of_nonneg_right (hρ j) hw
    _ = vol j * hatWeight r (x i) (x j) := one_mul _

lemma densityFilter_mem_Icc {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol ρ : ι → ℝ}
    (hvol : ∀ j, 0 < vol j) (hρ : ∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    densityFilter r x vol ρ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨densityFilter_nonneg r x hvol (fun j ↦ (hρ j).1) i,
   densityFilter_le_one r x hvol (fun j ↦ (hρ j).2) i⟩

lemma densityFilter_const {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol : ι → ℝ} (hvol : ∀ j, 0 < vol j) (c : ℝ) (i : ι) :
    densityFilter r x vol (fun _ ↦ c) i = c := by
  rw [densityFilter_apply]
  have hsum : (∑ j : ι, c * vol j * hatWeight r (x i) (x j)) =
      c * ∑ j : ι, vol j * hatWeight r (x i) (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, mul_div_cancel_right₀ c (densityFilter_denom_pos r x hvol i).ne']

lemma densityFilter_mono {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (r : ℝ) (x : ι → E) {vol ρ₁ ρ₂ : ι → ℝ}
    (hvol : ∀ j, 0 < vol j) (hρ : ∀ j, ρ₁ j ≤ ρ₂ j) (i : ι) :
    densityFilter r x vol ρ₁ i ≤ densityFilter r x vol ρ₂ i := by
  rw [densityFilter_apply, densityFilter_apply]
  refine div_le_div_of_nonneg_right ?_ (densityFilter_denom_pos r x hvol i).le
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hw := mul_nonneg (hvol j).le (hatWeight_nonneg r (x i) (x j))
  calc
    ρ₁ j * vol j * hatWeight r (x i) (x j)
        = ρ₁ j * (vol j * hatWeight r (x i) (x j)) := by ring
    _ ≤ ρ₂ j * (vol j * hatWeight r (x i) (x j)) :=
        mul_le_mul_of_nonneg_right (hρ j) hw
    _ = ρ₂ j * vol j * hatWeight r (x i) (x j) := by ring

/-! ### Smoothed Heaviside projection (Eq. 3) -/

/-- Smoothed Heaviside projection with steepness `β` and threshold `η`
(Wang–Lazarov–Sigmund 2011; corrected sum form of Eq. 3 in `arXiv:2101.08605`). -/
@[expose]
def smoothedHeaviside (β η t : ℝ) : ℝ :=
  (Real.tanh (β * η) + Real.tanh (β * (t - η))) /
    (Real.tanh (β * η) + Real.tanh (β * (1 - η)))

lemma smoothedHeaviside_def (β η t : ℝ) :
    smoothedHeaviside β η t =
      (Real.tanh (β * η) + Real.tanh (β * (t - η))) /
        (Real.tanh (β * η) + Real.tanh (β * (1 - η))) :=
  rfl

private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq, Real.tanh_eq]
  have ha : 0 < Real.exp a + Real.exp (-a) := by positivity
  have hb : 0 < Real.exp b + Real.exp (-b) := by positivity
  rw [div_lt_div_iff₀ ha hb]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  nlinarith [Real.exp_pos a, Real.exp_pos (-a), Real.exp_pos b, Real.exp_pos (-b)]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  have h := tanh_strictMono hx
  simpa using h

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma smoothedHeaviside_denom_pos {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) :
    0 < Real.tanh (β * η) + Real.tanh (β * (1 - η)) :=
  add_pos (tanh_pos_of_pos (mul_pos hβ hη0)) (tanh_pos_of_pos (mul_pos hβ (sub_pos.mpr hη1)))

@[simp]
lemma smoothedHeaviside_zero (β η : ℝ) :
    smoothedHeaviside β η 0 = 0 := by
  rw [smoothedHeaviside_def]
  have hneg : Real.tanh (β * (0 - η)) = -Real.tanh (β * η) := by
    have : β * (0 - η) = -(β * η) := by ring
    rw [this, Real.tanh_neg]
  rw [hneg, add_neg_cancel, zero_div]

@[simp]
lemma smoothedHeaviside_one {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) :
    smoothedHeaviside β η 1 = 1 := by
  rw [smoothedHeaviside_def]
  exact div_self (smoothedHeaviside_denom_pos hβ hη0 hη1).ne'

lemma smoothedHeaviside_strictMono {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) :
    StrictMono (smoothedHeaviside β η) := by
  intro t₁ t₂ ht
  rw [smoothedHeaviside_def, smoothedHeaviside_def]
  refine div_lt_div_of_pos_right ?_ (smoothedHeaviside_denom_pos hβ hη0 hη1)
  have harg : β * (t₁ - η) < β * (t₂ - η) := mul_lt_mul_of_pos_left (sub_lt_sub_right ht η) hβ
  exact add_lt_add_right (tanh_strictMono harg) (Real.tanh (β * η))

lemma smoothedHeaviside_mem_Icc {β η t : ℝ}
    (hβ : 0 < β) (hη0 : 0 < η) (hη1 : η < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    smoothedHeaviside β η t ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := (smoothedHeaviside_strictMono hβ hη0 hη1).monotone
  constructor
  · simpa [smoothedHeaviside_zero β η] using hmono ht.1
  · simpa [smoothedHeaviside_one hβ hη0 hη1] using hmono ht.2

private lemma tanh_add_tanh_eq (a b : ℝ) :
    Real.tanh a + Real.tanh b = Real.sinh (a + b) / (Real.cosh a * Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add]
  have hca : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hcb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  field_simp [hca, hcb]

private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hpos := sinh_pos_of_pos (neg_pos.mpr h)
    rw [Real.sinh_neg] at hpos
    linarith
  · exact (hx rfl).elim
  · exact (sinh_pos_of_pos h).ne'

lemma smoothedHeaviside_symm {β : ℝ} (hβ : β ≠ 0) (η t : ℝ) :
    smoothedHeaviside β (1 - η) (1 - t) = 1 - smoothedHeaviside β η t := by
  have h1 : 1 - (1 - η) = η := by ring
  have h2 : β * (1 - t - (1 - η)) = -(β * (t - η)) := by ring
  have hd : Real.tanh (β * η) + Real.tanh (β * (1 - η)) ≠ 0 := by
    rw [tanh_add_tanh_eq, show β * η + β * (1 - η) = β by ring]
    exact div_ne_zero (sinh_ne_zero_of_ne_zero hβ)
      (mul_ne_zero (Real.cosh_pos _).ne' (Real.cosh_pos _).ne')
  have hd' : Real.tanh (β * (1 - η)) + Real.tanh (β * (1 - (1 - η))) ≠ 0 := by
    rw [h1, add_comm]
    exact hd
  rw [smoothedHeaviside_def, smoothedHeaviside_def, h1, h2, Real.tanh_neg]
  set A := Real.tanh (β * η)
  set B := Real.tanh (β * (1 - η))
  set C := Real.tanh (β * (t - η))
  have hAB : A + B ≠ 0 := hd
  have hBA : B + A ≠ 0 := by rwa [add_comm]
  rw [eq_sub_iff_add_eq, div_add_div _ _ hBA hAB]
  rw [div_eq_one_iff_eq (mul_ne_zero hBA hAB)]
  ring

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rcases abs_le.mp h with ⟨hxy1, hxy2⟩
  have hy0 : 0 ≤ y := by linarith
  rcases le_total 0 x with hx | hx
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp y := Real.one_le_exp hy0
    have h3 : Real.exp (x - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : 0 ≤ (Real.exp y - Real.exp (-x)) * (1 - Real.exp (x - y)) :=
      mul_nonneg (by linarith) (by linarith)
    have he1 : Real.exp y * Real.exp (x - y) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-x) * Real.exp (x - y) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have h2 : 1 ≤ Real.exp y := Real.one_le_exp hy0
    have h3 : Real.exp (-x - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : 0 ≤ (Real.exp y - Real.exp x) * (1 - Real.exp (-x - y)) :=
      mul_nonneg (by linarith) (by linarith)
    have he1 : Real.exp y * Real.exp (-x - y) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp x * Real.exp (-x - y) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith

lemma smoothedHeaviside_eq_sinh_cosh {β η t : ℝ} (hβ : 0 < β) :
    smoothedHeaviside β η t =
      (Real.sinh (β * t) / Real.sinh β) *
        (Real.cosh (β * (1 - η)) / Real.cosh (β * (t - η))) := by
  rw [smoothedHeaviside_def]
  have ha : β * η + β * (t - η) = β * t := by ring
  have hb : β * η + β * (1 - η) = β := by ring
  rw [tanh_add_tanh_eq, tanh_add_tanh_eq, ha, hb]
  have hce : Real.cosh (β * η) ≠ 0 := (Real.cosh_pos _).ne'
  have hct : Real.cosh (β * (t - η)) ≠ 0 := (Real.cosh_pos _).ne'
  have hc1 : Real.cosh (β * (1 - η)) ≠ 0 := (Real.cosh_pos _).ne'
  have hsb : Real.sinh β ≠ 0 := (sinh_pos_of_pos hβ).ne'
  field_simp [hce, hct, hc1, hsb]

lemma smoothedHeaviside_anti_eta {β η₁ η₂ t : ℝ}
    (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hη : η₁ ≤ η₂) :
    smoothedHeaviside β η₂ t ≤ smoothedHeaviside β η₁ t := by
  rcases eq_or_lt_of_le hη with rfl | hηlt
  · exact le_rfl
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [smoothedHeaviside_zero]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · have hden (η : ℝ) : Real.tanh (β * η) + Real.tanh (β * (1 - η)) ≠ 0 := by
      rw [tanh_add_tanh_eq, show β * η + β * (1 - η) = β by ring]
      exact (div_pos (sinh_pos_of_pos hβ) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))).ne'
    rw [smoothedHeaviside_def, smoothedHeaviside_def, div_self (hden η₂), div_self (hden η₁)]
  rw [smoothedHeaviside_eq_sinh_cosh hβ, smoothedHeaviside_eq_sinh_cosh hβ]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · have hc1 : 0 < Real.cosh (β * (t - η₂)) := Real.cosh_pos _
    have hc2 : 0 < Real.cosh (β * (t - η₁)) := Real.cosh_pos _
    rw [div_le_div_iff₀ hc1 hc2]
    have hprod1 : Real.cosh (β * (1 - η₂)) * Real.cosh (β * (t - η₁)) =
        (Real.cosh (β * (1 + t - η₁ - η₂)) + Real.cosh (β * (1 - t + η₁ - η₂))) / 2 := by
      have ha : β * (1 + t - η₁ - η₂) = β * (1 - η₂) + β * (t - η₁) := by ring
      have hb : β * (1 - t + η₁ - η₂) = β * (1 - η₂) - β * (t - η₁) := by ring
      rw [ha, hb, Real.cosh_add, Real.cosh_sub]
      ring
    have hprod2 : Real.cosh (β * (1 - η₁)) * Real.cosh (β * (t - η₂)) =
        (Real.cosh (β * (1 + t - η₁ - η₂)) + Real.cosh (β * (1 - t + η₂ - η₁))) / 2 := by
      have ha : β * (1 + t - η₁ - η₂) = β * (1 - η₁) + β * (t - η₂) := by ring
      have hb : β * (1 - t + η₂ - η₁) = β * (1 - η₁) - β * (t - η₂) := by ring
      rw [ha, hb, Real.cosh_add, Real.cosh_sub]
      ring
    rw [hprod1, hprod2]
    refine div_le_div_of_nonneg_right
      (add_le_add_right ?_ (Real.cosh (β * (1 + t - η₁ - η₂)))) zero_le_two
    refine cosh_le_cosh_of_abs_le ?_
    have hpos : 0 < β * (1 - t) := mul_pos hβ (sub_pos.mpr ht1')
    have hdiff : 0 < β * (η₂ - η₁) := mul_pos hβ (sub_pos.mpr hηlt)
    rw [abs_le]
    constructor
    · have : β * (1 - t + η₁ - η₂) = β * (1 - t) - β * (η₂ - η₁) := by ring
      have : β * (1 - t + η₂ - η₁) = β * (1 - t) + β * (η₂ - η₁) := by ring
      linarith
    · have : β * (1 - t + η₁ - η₂) = β * (1 - t) - β * (η₂ - η₁) := by ring
      have : β * (1 - t + η₂ - η₁) = β * (1 - t) + β * (η₂ - η₁) := by ring
      linarith
  · exact div_nonneg (sinh_pos_of_pos (mul_pos hβ ht0')).le (sinh_pos_of_pos hβ).le

/-! ### Three-field projection scheme and high-β limit -/

/-- The three projected density fields `(ρ̄_ero, ρ̄_int, ρ̄_dil)` obtained from a filtered
field `ρ̃` using steepness `β` and thresholds `η_ero`, `η_int`, `η_dil` (Section 2). -/
@[expose]
def threeFieldProjection {ι : Type*} (β η_ero η_int η_dil : ℝ) (ρtilde : ι → ℝ) :
    (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ smoothedHeaviside β η_ero (ρtilde i),
   fun i ↦ smoothedHeaviside β η_int (ρtilde i),
   fun i ↦ smoothedHeaviside β η_dil (ρtilde i))

theorem threeFieldProjection_ordered {ι : Type*} {β η_ero η_int η_dil : ℝ}
    (hβ : 0 < β) (hdil : η_dil ≤ η_int) (hero : η_int ≤ η_ero)
    {ρtilde : ι → ℝ} (hρ : ∀ i, ρtilde i ∈ Set.Icc (0 : ℝ) 1) :
    let p := threeFieldProjection β η_ero η_int η_dil ρtilde
    (∀ i, p.1 i ≤ p.2.1 i) ∧ (∀ i, p.2.1 i ≤ p.2.2 i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact smoothedHeaviside_anti_eta hβ (hρ i).1 (hρ i).2 hero
  · exact smoothedHeaviside_anti_eta hβ (hρ i).1 (hρ i).2 hdil

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq]
    have h1 : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h2 : Real.exp x + Real.exp (-x) = Real.exp x * (1 + Real.exp (-2 * x)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      ring_nf
    rw [h1, h2, mul_div_mul_left _ _ (Real.exp_ne_zero x)]
  rw [heq]
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hnum : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hlim
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-2 * x)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hlim
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) := hnum.div hden (by norm_num)
  simpa using hdiv

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have heq : Real.tanh = fun x ↦ -Real.tanh (-x) := by
    ext x
    rw [Real.tanh_neg, neg_neg]
  rw [heq]
  simpa using (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

/-- As `β → +∞`, `smoothedHeaviside β η t → 0` for `t < η` (`0 < η < 1`). -/
theorem tendsto_smoothedHeaviside_of_lt {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ht : t < η) :
    Tendsto (fun β ↦ smoothedHeaviside β η t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β ↦ Real.tanh (β * η)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hη0)
  have h2 : Tendsto (fun β ↦ Real.tanh (β * (1 - η))) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hη1))
  have h3 : Tendsto (fun β ↦ Real.tanh (β * (t - η))) atTop (𝓝 (-1)) :=
    tendsto_tanh_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr ht))
  have hlim : Tendsto
      (fun β ↦ (Real.tanh (β * η) + Real.tanh (β * (t - η))) /
        (Real.tanh (β * η) + Real.tanh (β * (1 - η))))
      atTop (𝓝 ((1 + (-1)) / (1 + 1))) :=
    (h1.add h3).div (h1.add h2) (by norm_num)
  simpa [smoothedHeaviside_def] using hlim

/-- As `β → +∞`, `smoothedHeaviside β η t → 1` for `η < t` (`0 < η < 1`). -/
theorem tendsto_smoothedHeaviside_of_gt {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ht : η < t) :
    Tendsto (fun β ↦ smoothedHeaviside β η t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun β ↦ Real.tanh (β * η)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hη0)
  have h2 : Tendsto (fun β ↦ Real.tanh (β * (1 - η))) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hη1))
  have h3 : Tendsto (fun β ↦ Real.tanh (β * (t - η))) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr ht))
  have hlim : Tendsto
      (fun β ↦ (Real.tanh (β * η) + Real.tanh (β * (t - η))) /
        (Real.tanh (β * η) + Real.tanh (β * (1 - η))))
      atTop (𝓝 ((1 + 1) / (1 + 1))) :=
    (h1.add h3).div (h1.add h2) (by norm_num)
  simpa [smoothedHeaviside_def] using hlim

/-! ### Source erratum: product vs. sum in Eq. (3) and Eq. (18) -/

/-- Counterexample refuting the multiplicative formula
`(tanh (β * η) * tanh (β * (t - η))) / (tanh (β * η) * tanh (β * (1 - η)))`
printed in Eq. (3) (`Article.tex:151`) and Eq. (18) (`Article.tex:660`): at `t = 0` it
evaluates to `-1` rather than `0` (violating `0 ≤ ρ̄ ≤ 1`), and at `ε = 1/2` it does not
yield `tanh (β * (η_ε - η)) = 2 * ε - 1 = 0`. -/
theorem printedHeavisideProduct_counterexample :
    let printed (β η t : ℝ) :=
      (Real.tanh (β * η) * Real.tanh (β * (t - η))) /
        (Real.tanh (β * η) * Real.tanh (β * (1 - η)))
    printed 1 (1 / 2) 0 = -1 ∧ printed 1 (1 / 2) 0 ≠ 0 := by
  intro printed
  have hne : Real.tanh (1 * (1 / 2 : ℝ)) ≠ 0 :=
    (tanh_pos_of_pos (by norm_num)).ne'
  have hval : printed 1 (1 / 2) 0 = -1 := by
    dsimp [printed]
    have h1 : (1 : ℝ) * (0 - 1 / 2) = -(1 * (1 / 2)) := by norm_num
    have h2 : (1 : ℝ) * (1 - 1 / 2) = 1 * (1 / 2) := by norm_num
    rw [h1, h2, Real.tanh_neg]
    field_simp [hne]
    simpa using hne
  exact ⟨hval, by rw [hval]; norm_num⟩

end

end Papers.arxiv_2101_08605
