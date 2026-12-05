module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2109_12198.DiametersAndWeights

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concave Radial Profile `f` and Second-Derivative Identity

This module establishes the analytical properties of the radial metric profile `auxF` and its
real-line concave extension `auxFExt` from Section 3.D and the Appendix of Lekang and Lamperski,
*Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic Adaptive
Control* (`arXiv:2109.12198v1`).

## Main declarations

* `Papers.arxiv_2109_12198.auxF_pos`, `Papers.arxiv_2109_12198.auxF_mono`,
  `Papers.arxiv_2109_12198.auxF_strictMonoOn`, `Papers.arxiv_2109_12198.auxF_le_auxPhi`,
  `Papers.arxiv_2109_12198.auxF_le_self`: positivity, monotonicity, and comparison bounds.
* `Papers.arxiv_2109_12198.concaveOn_auxF`,
  `Papers.arxiv_2109_12198.concaveOn_auxFExt`,
  `Papers.arxiv_2109_12198.convexOn_neg_auxFExt`,
  `Papers.arxiv_2109_12198.lipschitzWith_one_auxFExt`,
  `Papers.arxiv_2109_12198.continuousOn_auxF`,
  `Papers.arxiv_2109_12198.auxF_add_le`: global concavity, `1`-Lipschitz continuity, and
  subadditivity (`appendixGen.tex:17–32, 84`).
* `Papers.arxiv_2109_12198.hasDerivAt_auxH`, `Papers.arxiv_2109_12198.hasDerivAt_auxVarphi`,
  `Papers.arxiv_2109_12198.hasDerivAt_auxPhi`, `Papers.arxiv_2109_12198.hasDerivAt_auxG`,
  `Papers.arxiv_2109_12198.hasDerivAt_auxF_of_lt`,
  `Papers.arxiv_2109_12198.deriv_deriv_auxF`,
  `Papers.arxiv_2109_12198.deriv_deriv_auxF_nonpos`: pointwise first and second derivatives and
  the second-derivative ODE (`eq:fsecond`, `appendixGen.tex:24–26, 134`).

## Source correspondence

* `general.tex`, Section 3.D, Eqs. `\label{eq:fDef}`, `\label{eq:fInt}`.
* `appendixGen.tex`, lines 17–32, 84, 133–134, Eq. `\label{eq:fsecond}` (lines 22–26).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory Set
open scoped Topology

section ConcaveRadialProfile

variable {σMin α M R₁ R₂ : ℝ} {κ : ℝ → ℝ}

private lemma intervalIntegrable_auxVarphi'
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (auxVarphi σMin α M κ) volume a b :=
  ((continuousOn_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int).mono
    fun _ (hx : _ ∈ Set.uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

private lemma intervalIntegrable_auxVarphi_inv'
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ (auxVarphi σMin α M κ s)⁻¹) volume a b :=
  (((continuousOn_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int).inv₀ fun x _ ↦
    (auxVarphi_pos σMin α M κ x).ne').mono
    fun _ (hx : _ ∈ Set.uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

private lemma intervalIntegrable_auxPhi_div_auxVarphi'
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ auxPhi σMin α M κ s / auxVarphi σMin α M κ s) volume a b :=
  (((continuousOn_auxPhi (σMin := σMin) (α := α) (M := M) hκ_int).div
    (continuousOn_auxVarphi hκ_int) fun x _ ↦
      (auxVarphi_pos σMin α M κ x).ne').mono fun _ (hx : _ ∈ Set.uIcc a b) ↦
        (le_min ha hb).trans hx.1).intervalIntegrable

private lemma intervalIntegrable_auxVarphi_mul_auxG (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s) volume a b :=
  (((continuousOn_auxVarphi (σMin := σMin) (α := α) (M := M) hκ_int).mul
    (continuousOn_auxG hR₁ hR₂ hκ_int)).mono fun _ (hx : _ ∈ Set.uIcc a b) ↦
      (le_min ha hb).trans hx.1).intervalIntegrable

/-- Value `auxF σMin α M R₁ R₂ κ 0 = 0` for `R₂ ≥ 0` (`appendixGen.tex:20`). -/
theorem auxF_zero (σMin α M R₁ : ℝ) {R₂ : ℝ} (hR₂ : 0 ≤ R₂) (κ : ℝ → ℝ) :
    auxF σMin α M R₁ R₂ κ 0 = 0 := by
  rw [auxF_apply, min_eq_left hR₂, intervalIntegral.integral_same]

/-- For `R₂ ≤ r`, `auxF σMin α M R₁ R₂ κ r = auxF σMin α M R₁ R₂ κ R₂`. -/
theorem auxF_eq_of_ge (σMin α M R₁ : ℝ) {R₂ r : ℝ} (hr : R₂ ≤ r) (κ : ℝ → ℝ) :
    auxF σMin α M R₁ R₂ κ r = auxF σMin α M R₁ R₂ κ R₂ := by
  rw [auxF_apply, auxF_apply, min_eq_right hr, min_eq_right le_rfl]

/-- Agreement of `auxF` and `auxFExt` on `[0, ∞)` when `R₂ ≥ 0`. -/
theorem auxF_eq_auxFExt (σMin α M R₁ : ℝ) {R₂ r : ℝ} (hR₂ : 0 ≤ R₂) (hr : 0 ≤ r) (κ : ℝ → ℝ) :
    auxF σMin α M R₁ R₂ κ r = auxFExt σMin α M R₁ R₂ κ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [auxF_zero σMin α M R₁ hR₂ κ, auxFExt_apply]; simp
  · rw [auxFExt_apply]; simp [hpos.not_ge]

/-- Nonnegativity of `auxF σMin α M R₁ R₂ κ r` for `r ≥ 0`. -/
theorem auxF_nonneg (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ auxF σMin α M R₁ R₂ κ r := by
  rw [auxF_apply]
  refine intervalIntegral.integral_nonneg (le_min hr hR₂.le) fun s hs ↦ ?_
  exact mul_nonneg (auxVarphi_pos σMin α M κ s).le
    ((by positivity : (0 : ℝ) ≤ 1 / 2).trans
      (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int hs.1))

/-- Strict positivity of `auxF σMin α M R₁ R₂ κ r` for `r > 0`. -/
theorem auxF_pos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 < r) :
    0 < auxF σMin α M R₁ R₂ κ r := by
  rw [auxF_apply]
  set m := min r R₂
  have hm_pos : 0 < m := lt_min hr hR₂
  have hanti : AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) :=
    auxVarphi_antitone hα hM hκ_nonneg hκ_int
  have hle :
      ∫ _ in (0 : ℝ)..m, auxVarphi σMin α M κ m * (1 / 2) ≤
        ∫ s in (0 : ℝ)..m, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s :=
    intervalIntegral.integral_mono_on hm_pos.le intervalIntegrable_const
      (intervalIntegrable_auxVarphi_mul_auxG hR₁.le hR₂.le hκ_int le_rfl hm_pos.le) fun s hs ↦
        mul_le_mul (hanti hs.1 hm_pos.le hs.2)
          (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int hs.1) (by positivity)
          (auxVarphi_pos σMin α M κ s).le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact (mul_pos hm_pos (mul_pos (auxVarphi_pos σMin α M κ m) (by positivity))).trans_le hle

/-- Monotonicity of `auxF σMin α M R₁ R₂ κ` on `[0, ∞)` (`appendixGen.tex:20`). -/
theorem auxF_mono (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    MonotoneOn (auxF σMin α M R₁ R₂ κ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [auxF_apply, auxF_apply]
  have hm1 : 0 ≤ min r₁ R₂ := le_min hr₁ hR₂.le
  have hm2 : 0 ≤ min r₂ R₂ := le_min hr₂ hR₂.le
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi_mul_auxG
      (σMin := σMin) (α := α) (M := M) hR₁.le hR₂.le hκ_int le_rfl hm1)
    (intervalIntegrable_auxVarphi_mul_auxG hR₁.le hR₂.le hκ_int hm1 hm2)
  have hnonneg :
      0 ≤ ∫ s in min r₁ R₂..min r₂ R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s :=
    intervalIntegral.integral_nonneg (min_le_min_right R₂ hle) fun s hs ↦
      mul_nonneg (auxVarphi_pos σMin α M κ s).le
        ((by positivity : (0 : ℝ) ≤ 1 / 2).trans
          (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int (le_trans hm1 hs.1)))
  linarith

/-- Strict monotonicity of `auxF σMin α M R₁ R₂ κ` on `[0, R₂]`. -/
theorem auxF_strictMonoOn (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    StrictMonoOn (auxF σMin α M R₁ R₂ κ) (Set.Icc 0 R₂) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [auxF_apply, auxF_apply, min_eq_left hr₁.2, min_eq_left hr₂.2]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxVarphi_mul_auxG
      (σMin := σMin) (α := α) (M := M) hR₁.le hR₂.le hκ_int le_rfl hr₁.1)
    (intervalIntegrable_auxVarphi_mul_auxG hR₁.le hR₂.le hκ_int hr₁.1 hr₂.1)
  have hanti : AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) :=
    auxVarphi_antitone hα hM hκ_nonneg hκ_int
  have hpos : 0 < ∫ s in r₁..r₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s := by
    have hle :
        ∫ _ in r₁..r₂, auxVarphi σMin α M κ r₂ * (1 / 2) ≤
          ∫ s in r₁..r₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s :=
      intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
        (intervalIntegrable_auxVarphi_mul_auxG hR₁.le hR₂.le hκ_int hr₁.1 hr₂.1) fun s hs ↦
          mul_le_mul (hanti (le_trans hr₁.1 hs.1) hr₂.1 hs.2)
            (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int (le_trans hr₁.1 hs.1)) (by positivity)
            (auxVarphi_pos σMin α M κ s).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hmul : 0 < (r₂ - r₁) * (auxVarphi σMin α M κ r₂ * (1 / 2)) :=
      mul_pos (sub_pos.mpr hlt) (mul_pos (auxVarphi_pos σMin α M κ r₂) (by positivity))
    exact hmul.trans_le hle
  linarith

/-- Upper bound `auxF σMin α M R₁ R₂ κ r ≤ auxPhi σMin α M κ r` for `r ≥ 0`
(`appendixGen.tex:133, 201`). -/
theorem auxF_le_auxPhi (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    auxF σMin α M R₁ R₂ κ r ≤ auxPhi σMin α M κ r := by
  rw [auxF_apply]
  have hm : 0 ≤ min r R₂ := le_min hr hR₂.le
  have h1 :
      ∫ s in (0 : ℝ)..min r R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s ≤
        ∫ s in (0 : ℝ)..min r R₂, auxVarphi σMin α M κ s :=
    intervalIntegral.integral_mono_on hm
      (intervalIntegrable_auxVarphi_mul_auxG hR₁.le hR₂.le hκ_int le_rfl hm)
      (intervalIntegrable_auxVarphi' hκ_int le_rfl hm) fun s hs ↦
        mul_le_of_le_one_right (auxVarphi_pos σMin α M κ s).le
          (auxG_le_one hα hM hR₁ hR₂ hκ_nonneg hκ_int hs.1)
  have h2 : auxPhi σMin α M κ (min r R₂) ≤ auxPhi σMin α M κ r :=
    (auxPhi_mono hκ_int) hm hr (min_le_left r R₂)
  rw [← auxPhi_apply] at h1
  exact h1.trans h2

/-- Upper bound `auxF σMin α M R₁ R₂ κ r ≤ r` for `r ≥ 0` (`appendixGen.tex:201`). -/
theorem auxF_le_self (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    auxF σMin α M R₁ R₂ κ r ≤ r :=
  (auxF_le_auxPhi hα hM hR₁ hR₂ hκ_nonneg hκ_int hr).trans
    (auxPhi_le_self hα hM hκ_nonneg hκ_int hr)

/-- Upper bound `auxF σMin α M R₁ R₂ κ r ≤ R₂` for `r ≥ 0`. -/
theorem auxF_le_right (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) {r : ℝ} (hr : 0 ≤ r) :
    auxF σMin α M R₁ R₂ κ r ≤ R₂ := by
  rcases le_or_gt r R₂ with hle | hgt
  · exact (auxF_le_self hα hM hR₁ hR₂ hκ_nonneg hκ_int hr).trans hle
  · rw [auxF_eq_of_ge σMin α M R₁ hgt.le κ]
    exact auxF_le_self hα hM hR₁ hR₂ hκ_nonneg hκ_int hR₂.le

private def auxFDerivProfile (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s ≤ R₂ then auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s else 0

private lemma auxFDerivProfile_nonneg (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) (s : ℝ) :
    0 ≤ auxFDerivProfile σMin α M R₁ R₂ κ s := by
  dsimp [auxFDerivProfile]
  split_ifs with hs0 hsR₂
  · exact zero_le_one
  · exact mul_nonneg (auxVarphi_pos σMin α M κ s).le
      ((by positivity : (0 : ℝ) ≤ 1 / 2).trans
        (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int (lt_of_not_ge hs0).le))
  · exact le_rfl

private lemma auxFDerivProfile_le_one (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) (s : ℝ) :
    auxFDerivProfile σMin α M R₁ R₂ κ s ≤ 1 := by
  dsimp [auxFDerivProfile]
  split_ifs with hs0 hsR₂
  · exact le_rfl
  · have hs_nonneg : 0 ≤ s := (lt_of_not_ge hs0).le
    have hg1 : auxG σMin α M R₁ R₂ κ s ≤ 1 := auxG_le_one hα hM hR₁ hR₂ hκ_nonneg hκ_int hs_nonneg
    calc
      auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s
          ≤ auxVarphi σMin α M κ s * 1 :=
            mul_le_mul_of_nonneg_left hg1 (auxVarphi_pos σMin α M κ s).le
      _ = auxVarphi σMin α M κ s := mul_one _
      _ ≤ 1 := auxVarphi_le_one hα hM hκ_nonneg hs_nonneg
  · exact zero_le_one

private lemma auxFDerivProfile_antitone (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    Antitone (auxFDerivProfile σMin α M R₁ R₂ κ) := by
  intro s₁ s₂ hle
  by_cases hs₁ : s₁ ≤ 0
  · have h1 : auxFDerivProfile σMin α M R₁ R₂ κ s₁ = 1 := by simp [auxFDerivProfile, hs₁]
    rw [h1]
    exact auxFDerivProfile_le_one hα hM hR₁ hR₂ hκ_nonneg hκ_int s₂
  · have hs₁_pos : 0 < s₁ := lt_of_not_ge hs₁
    have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hle
    by_cases hs₂ : s₂ ≤ R₂
    · simp only [auxFDerivProfile, hs₁, hle.trans hs₂, hs₂_pos.not_ge, hs₂, ↓reduceIte]
      have hφ : AntitoneOn (auxVarphi σMin α M κ) (Set.Ici 0) :=
        auxVarphi_antitone hα hM hκ_nonneg hκ_int
      have hg : AntitoneOn (auxG σMin α M R₁ R₂ κ) (Set.Ici 0) :=
        auxG_antitone hα hM hR₁ hR₂ hκ_nonneg hκ_int
      exact mul_le_mul (hφ hs₁_pos.le hs₂_pos.le hle) (hg hs₁_pos.le hs₂_pos.le hle)
        ((by positivity : (0 : ℝ) ≤ 1 / 2).trans
          (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int hs₂_pos.le))
        (auxVarphi_pos σMin α M κ s₁).le
    · have h2 : auxFDerivProfile σMin α M R₁ R₂ κ s₂ = 0 := by
        simp [auxFDerivProfile, hs₂_pos.not_ge, hs₂]
      rw [h2]
      exact auxFDerivProfile_nonneg hα hM hR₁ hR₂ hκ_nonneg hκ_int s₁

private lemma intervalIntegrable_auxFDerivProfile (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) (a b : ℝ) :
    IntervalIntegrable (auxFDerivProfile σMin α M R₁ R₂ κ) volume a b := by
  have h0 : ∀ c : ℝ, IntervalIntegrable (auxFDerivProfile σMin α M R₁ R₂ κ) volume 0 c := by
    intro c
    rcases le_or_gt c 0 with hc | hc
    · refine IntervalIntegrable.congr_ae (f := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      rw [Set.uIoc_of_ge hc] at hx
      simp [auxFDerivProfile, hx.2]
    · rcases le_or_gt c R₂ with hcR | hcR
      · refine IntervalIntegrable.congr_ae
          (f := fun s ↦ auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s)
          (intervalIntegrable_auxVarphi_mul_auxG hR₁ hR₂ hκ_int le_rfl hc.le) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        rw [Set.uIoc_of_le hc.le] at hx
        simp [auxFDerivProfile, hx.1.not_ge, hx.2.trans hcR]
      · have h1 : IntervalIntegrable (auxFDerivProfile σMin α M R₁ R₂ κ) volume 0 R₂ := by
          refine IntervalIntegrable.congr_ae
            (f := fun s ↦ auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s)
            (intervalIntegrable_auxVarphi_mul_auxG hR₁ hR₂ hκ_int le_rfl hR₂) ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
          rw [Set.uIoc_of_le hR₂] at hx
          simp [auxFDerivProfile, hx.1.not_ge, hx.2]
        have h2 : IntervalIntegrable (auxFDerivProfile σMin α M R₁ R₂ κ) volume R₂ c := by
          refine IntervalIntegrable.congr_ae (f := fun _ ↦ (0 : ℝ)) intervalIntegrable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
          rw [Set.uIoc_of_le hcR.le] at hx
          simp [auxFDerivProfile, (hR₂.trans_lt hx.1).not_ge, hx.1.not_ge]
        exact h1.trans h2
  exact (h0 a).symm.trans (h0 b)

private lemma auxFExt_eq_integral_profile (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) (r : ℝ) :
    auxFExt σMin α M R₁ R₂ κ r = ∫ s in (0 : ℝ)..r, auxFDerivProfile σMin α M R₁ R₂ κ s := by
  rw [auxFExt_apply]
  split_ifs with hr
  · have hcongr :
        ∫ s in (0 : ℝ)..r, auxFDerivProfile σMin α M R₁ R₂ κ s = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_ge hr] at hx
      simp [auxFDerivProfile, hx.2]
    rw [hcongr]
    simp
  · have hr_pos : 0 < r := lt_of_not_ge hr
    rw [auxF_apply]
    rcases le_or_gt r R₂ with hrR | hrR
    · rw [min_eq_left hrR]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le hr_pos.le] at hx
      simp [auxFDerivProfile, hx.1.not_ge, hx.2.trans hrR]
    · rw [min_eq_right hrR.le]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_auxFDerivProfile
          (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂) hR₁ hR₂ hκ_int 0 R₂)
        (intervalIntegrable_auxFDerivProfile hR₁ hR₂ hκ_int R₂ r)
      have h1 :
          ∫ s in (0 : ℝ)..R₂, auxFDerivProfile σMin α M R₁ R₂ κ s =
            ∫ s in (0 : ℝ)..R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with x hx
        rw [Set.uIoc_of_le hR₂] at hx
        simp [auxFDerivProfile, hx.1.not_ge, hx.2]
      have h2 : ∫ s in R₂..r, auxFDerivProfile σMin α M R₁ R₂ κ s = 0 := by
        have hzero :
            ∫ s in R₂..r, auxFDerivProfile σMin α M R₁ R₂ κ s = ∫ _ in R₂..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with x hx
          rw [Set.uIoc_of_le hrR.le] at hx
          simp [auxFDerivProfile, (hR₂.trans_lt hx.1).not_ge, hx.1.not_ge]
        rw [hzero]
        simp
      linarith

private lemma auxFExt_sub_eq_integral_profile (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) (a b : ℝ) :
    auxFExt σMin α M R₁ R₂ κ b - auxFExt σMin α M R₁ R₂ κ a =
      ∫ s in a..b, auxFDerivProfile σMin α M R₁ R₂ κ s := by
  rw [auxFExt_eq_integral_profile hR₁ hR₂ hκ_int a,
    auxFExt_eq_integral_profile hR₁ hR₂ hκ_int b]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxFDerivProfile
      (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂) hR₁ hR₂ hκ_int 0 a)
    (intervalIntegrable_auxFDerivProfile hR₁ hR₂ hκ_int a b)]

/-- Global concavity of `auxFExt σMin α M R₁ R₂ κ` on `ℝ` (`appendixGen.tex:84`). -/
theorem concaveOn_auxFExt (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ConcaveOn ℝ Set.univ (auxFExt σMin α M R₁ R₂ κ) := by
  refine LinearOrder.concaveOn_of_lt convex_univ ?_
  intro x _ y _ hxy a b ha hb hab
  set z := a * x + b * y
  have hzx : z - x = b * (y - x) := by
    calc
      z - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
      _ = b * (y - x) := by ring
  have hyz : y - z = a * (y - x) := by
    calc
      y - z = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (y - x) := by ring
  have hxz_lt : x < z := by nlinarith
  have hzy_lt : z < y := by nlinarith
  have hanti : Antitone (auxFDerivProfile σMin α M R₁ R₂ κ) :=
    auxFDerivProfile_antitone hα hM hR₁ hR₂ hκ_nonneg hκ_int
  have hlow1 :
      (z - x) * auxFDerivProfile σMin α M R₁ R₂ κ z ≤
        auxFExt σMin α M R₁ R₂ κ z - auxFExt σMin α M R₁ R₂ κ x := by
    rw [auxFExt_sub_eq_integral_profile hR₁.le hR₂.le hκ_int x z]
    have hle := intervalIntegral.integral_mono_on hxz_lt.le intervalIntegrable_const
      (intervalIntegrable_auxFDerivProfile hR₁.le hR₂.le hκ_int x z) fun s hs ↦ hanti hs.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hup2 :
      auxFExt σMin α M R₁ R₂ κ y - auxFExt σMin α M R₁ R₂ κ z ≤
        (y - z) * auxFDerivProfile σMin α M R₁ R₂ κ z := by
    rw [auxFExt_sub_eq_integral_profile hR₁.le hR₂.le hκ_int z y]
    have hle := intervalIntegral.integral_mono_on hzy_lt.le
      (intervalIntegrable_auxFDerivProfile hR₁.le hR₂.le hκ_int z y) intervalIntegrable_const
      fun s hs ↦ hanti hs.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hmul1 := mul_le_mul_of_nonneg_left hlow1 ha.le
  have hmul2 := mul_le_mul_of_nonneg_left hup2 hb.le
  have heq_mid :
      a * ((z - x) * auxFDerivProfile σMin α M R₁ R₂ κ z) =
        b * ((y - z) * auxFDerivProfile σMin α M R₁ R₂ κ z) := by
    rw [hzx, hyz]; ring
  have hcomb :
      b * (auxFExt σMin α M R₁ R₂ κ y - auxFExt σMin α M R₁ R₂ κ z) ≤
        a * (auxFExt σMin α M R₁ R₂ κ z - auxFExt σMin α M R₁ R₂ κ x) := by linarith
  simp only [smul_eq_mul]
  calc
    a * auxFExt σMin α M R₁ R₂ κ x + b * auxFExt σMin α M R₁ R₂ κ y
        ≤ (a + b) * auxFExt σMin α M R₁ R₂ κ z := by linarith
    _ = auxFExt σMin α M R₁ R₂ κ (a * x + b * y) := by rw [hab, one_mul]

/-- Concavity of `auxF σMin α M R₁ R₂ κ` on `[0, ∞)` (`appendixGen.tex:17, 21`). -/
theorem concaveOn_auxF (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ConcaveOn ℝ (Set.Ici 0) (auxF σMin α M R₁ R₂ κ) := by
  have hc : ConcaveOn ℝ Set.univ (auxFExt σMin α M R₁ R₂ κ) :=
    concaveOn_auxFExt hα hM hR₁ hR₂ hκ_nonneg hκ_int
  exact (hc.subset (Set.subset_univ _) (convex_Ici 0)).congr
    fun _ hx ↦ (auxF_eq_auxFExt σMin α M R₁ hR₂.le hx κ).symm

/-- Global convexity of `-auxFExt σMin α M R₁ R₂ κ` on `ℝ` (`appendixGen.tex:84`). -/
theorem convexOn_neg_auxFExt (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ConvexOn ℝ Set.univ (-auxFExt σMin α M R₁ R₂ κ) :=
  (concaveOn_auxFExt hα hM hR₁ hR₂ hκ_nonneg hκ_int).neg

/-- Global `1`-Lipschitz continuity of `auxFExt σMin α M R₁ R₂ κ` on `ℝ`. -/
theorem lipschitzWith_one_auxFExt (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    LipschitzWith 1 (auxFExt σMin α M R₁ R₂ κ) := by
  have hordered :
      ∀ {x y : ℝ}, x ≤ y →
        0 ≤ auxFExt σMin α M R₁ R₂ κ y - auxFExt σMin α M R₁ R₂ κ x ∧
        auxFExt σMin α M R₁ R₂ κ y - auxFExt σMin α M R₁ R₂ κ x ≤ y - x := by
    intro x y hle
    rw [auxFExt_sub_eq_integral_profile hR₁.le hR₂.le hκ_int x y]
    refine ⟨intervalIntegral.integral_nonneg hle fun s _ ↦
      auxFDerivProfile_nonneg hα hM hR₁ hR₂ hκ_nonneg hκ_int s, ?_⟩
    have hup :
        ∫ s in x..y, auxFDerivProfile σMin α M R₁ R₂ κ s ≤ ∫ _ in x..y, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hle
        (intervalIntegrable_auxFDerivProfile hR₁.le hR₂.le hκ_int x y) intervalIntegrable_const
        fun s _ ↦ auxFDerivProfile_le_one hα hM hR₁ hR₂ hκ_nonneg hκ_int s
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hup
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hle | hle
  · obtain ⟨h0, h1⟩ := hordered hle
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h1
  · obtain ⟨h0, h1⟩ := hordered hle
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h1

/-- Global `1`-Lipschitz continuity of `-auxFExt σMin α M R₁ R₂ κ` on `ℝ`. -/
theorem lipschitzWith_one_neg_auxFExt (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    LipschitzWith 1 (-auxFExt σMin α M R₁ R₂ κ) :=
  (lipschitzWith_one_auxFExt hα hM hR₁ hR₂ hκ_nonneg hκ_int).neg

/-- Continuity of `auxF σMin α M R₁ R₂ κ` on `[0, ∞)`. -/
theorem continuousOn_auxF (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    ContinuousOn (auxF σMin α M R₁ R₂ κ) (Set.Ici 0) :=
  (lipschitzWith_one_auxFExt hα hM hR₁ hR₂ hκ_nonneg hκ_int).continuous.continuousOn.congr
    fun _ hr ↦ auxF_eq_auxFExt σMin α M R₁ hR₂.le hr κ

/-- Subadditivity `auxF ... (a + b) ≤ auxF ... a + auxF ... b` for `a, b ≥ 0`
(`appendixGen.tex:30-31`). -/
theorem auxF_add_le (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    auxF σMin α M R₁ R₂ κ (a + b) ≤ auxF σMin α M R₁ R₂ κ a + auxF σMin α M R₁ R₂ κ b := by
  rw [auxF_eq_auxFExt σMin α M R₁ hR₂.le (add_nonneg ha hb) κ,
    auxF_eq_auxFExt σMin α M R₁ hR₂.le ha κ, auxF_eq_auxFExt σMin α M R₁ hR₂.le hb κ,
    auxFExt_eq_integral_profile hR₁.le hR₂.le hκ_int (a + b),
    auxFExt_eq_integral_profile hR₁.le hR₂.le hκ_int a,
    auxFExt_eq_integral_profile hR₁.le hR₂.le hκ_int b]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxFDerivProfile
      (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂) hR₁.le hR₂.le hκ_int 0 a)
    (intervalIntegrable_auxFDerivProfile hR₁.le hR₂.le hκ_int a (a + b))
  have hshift :
      ∫ s in a..(a + b), auxFDerivProfile σMin α M R₁ R₂ κ s =
        ∫ s in (0 : ℝ)..b, auxFDerivProfile σMin α M R₁ R₂ κ (s + a) := by
    simp [add_comm]
  have hanti : Antitone (auxFDerivProfile σMin α M R₁ R₂ κ) :=
    auxFDerivProfile_antitone hα hM hR₁ hR₂ hκ_nonneg hκ_int
  have hint_shift :
      IntervalIntegrable (fun s ↦ auxFDerivProfile σMin α M R₁ R₂ κ (s + a)) volume 0 b := by
    simpa using (intervalIntegrable_auxFDerivProfile
      (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂)
      hR₁.le hR₂.le hκ_int (0 + a) (b + a)).comp_add_right a
  have hle :
      ∫ s in (0 : ℝ)..b, auxFDerivProfile σMin α M R₁ R₂ κ (s + a) ≤
        ∫ s in (0 : ℝ)..b, auxFDerivProfile σMin α M R₁ R₂ κ s :=
    intervalIntegral.integral_mono_on hb hint_shift
      (intervalIntegrable_auxFDerivProfile hR₁.le hR₂.le hκ_int 0 b) fun s _ ↦ hanti (by linarith)
  linarith

/-! #### Pointwise derivatives and second-derivative formula (`eq:fsecond`) -/

private lemma stronglyMeasurableAtFilter_of_intervalIntegrable {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_int : ∀ u ≥ 0, IntervalIntegrable f volume 0 u) :
    StronglyMeasurableAtFilter f (𝓝 r) volume :=
  ⟨Set.Ioc 0 (r + 1), Ioc_mem_nhds hr (by linarith),
    (hf_int (r + 1) (by linarith)).1.aestronglyMeasurable⟩

/-- First derivative of `auxH σMin α M κ` at `r > 0` where `κ` is continuous. -/
theorem hasDerivAt_auxH {r : ℝ} (hr : 0 < r)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    HasDerivAt (auxH σMin α M κ) ((1 / σMin ^ 2) * ((1 / 2 : ℝ) * (r * κ r) + α * M)) r := by
  rw [auxH_def]
  have hmul_cont : ContinuousAt (fun s : ℝ ↦ s * κ s) r := continuousAt_id.mul hκr
  have hint_deriv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, s * κ s) (r * κ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hκ_int r hr.le)
      (stronglyMeasurableAtFilter_of_intervalIntegrable hr hκ_int) hmul_cont
  have hlin : HasDerivAt (fun u : ℝ ↦ α * M * u) (α * M) r := by
    simpa using (hasDerivAt_id r).const_mul (α * M)
  exact ((hint_deriv.const_mul (1 / 2 : ℝ)).add hlin).const_mul (1 / σMin ^ 2)

/-- `deriv (auxH σMin α M κ) r` at `r > 0` where `κ` is continuous (`appendixGen.tex:134`). -/
theorem deriv_auxH {r : ℝ} (hr : 0 < r)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    deriv (auxH σMin α M κ) r = (1 / σMin ^ 2) * ((1 / 2 : ℝ) * (r * κ r) + α * M) :=
  (hasDerivAt_auxH hr hκ_int hκr).deriv

/-- Nonnegativity of `deriv (auxH σMin α M κ) r` at `r > 0` where `κ` is continuous. -/
theorem deriv_auxH_nonneg (hα : 0 ≤ α) (hM : 0 ≤ M) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s) {r : ℝ}
    (hr : 0 < r) (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    0 ≤ deriv (auxH σMin α M κ) r := by
  rw [deriv_auxH hr hκ_int hκr]
  have hκ0 : 0 ≤ κ r := hκ_nonneg r hr
  positivity

/-- First derivative of `auxVarphi σMin α M κ` at `r > 0` where `κ` is continuous. -/
theorem hasDerivAt_auxVarphi {r : ℝ} (hr : 0 < r)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    HasDerivAt (auxVarphi σMin α M κ)
      (-deriv (auxH σMin α M κ) r * auxVarphi σMin α M κ r) r := by
  rw [auxVarphi_def]
  have hh := hasDerivAt_auxH (σMin := σMin) (α := α) (M := M) hr hκ_int hκr
  rw [hh.deriv]
  simpa [auxVarphi_apply, mul_comm] using hh.neg.exp

/-- First derivative of `auxPhi σMin α M κ` at `r > 0`. -/
theorem hasDerivAt_auxPhi {r : ℝ} (hr : 0 < r)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    HasDerivAt (auxPhi σMin α M κ) (auxVarphi σMin α M κ r) r := by
  rw [auxPhi_def]
  have hcont : ContinuousAt (auxVarphi σMin α M κ) r :=
    ((continuousOn_auxVarphi hκ_int) r hr.le).continuousAt (Ici_mem_nhds hr)
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_auxVarphi' hκ_int le_rfl hr.le)
    (stronglyMeasurableAtFilter_of_intervalIntegrable hr fun _ hu ↦
      intervalIntegrable_auxVarphi' (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hu)
    hcont

private lemma hasDerivAt_integral_min_right {f : ℝ → ℝ} {R r : ℝ} (hr : 0 < r)
    (hne : r ≠ R) (hf_int : ∀ u ≥ 0, IntervalIntegrable f volume 0 u)
    (hf_cont : ContinuousAt f r) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..min u R, f s)
      (f r * (if r < R then 1 else 0)) r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..min u R, f s) =ᶠ[𝓝 r]
        (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, f s) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [min_eq_left hu.le]
    have hd : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, f s) (f r) r :=
      intervalIntegral.integral_hasDerivAt_right (hf_int r hr.le)
        (stronglyMeasurableAtFilter_of_intervalIntegrable hr hf_int) hf_cont
    simpa [hlt] using hd.congr_of_eventuallyEq hev
  · have hev : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..min u R, f s) =ᶠ[𝓝 r]
        (fun _ : ℝ ↦ ∫ s in (0 : ℝ)..R, f s) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [min_eq_right hu.le]
    simpa [hgt.not_gt] using (hasDerivAt_const r (∫ s in (0 : ℝ)..R, f s)).congr_of_eventuallyEq hev

/-- First derivative of `auxG σMin α M R₁ R₂ κ` at `r > 0` with `r ≠ R₁` and `r ≠ R₂`. -/
theorem hasDerivAt_auxG {r : ℝ} (hr : 0 < r) (hr1 : r ≠ R₁) (hr2 : r ≠ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    HasDerivAt (auxG σMin α M R₁ R₂ κ)
      (-(auxXi σMin α M R₁ κ / 4) * (auxVarphi σMin α M κ r)⁻¹ * (if r < R₁ then 1 else 0) -
        (auxBeta σMin α M R₂ κ / 4) * (auxPhi σMin α M κ r / auxVarphi σMin α M κ r) *
          (if r < R₂ then 1 else 0)) r := by
  rw [auxG_def]
  have hφ_cont : ContinuousAt (auxVarphi σMin α M κ) r :=
    ((continuousOn_auxVarphi hκ_int) r hr.le).continuousAt (Ici_mem_nhds hr)
  have hΦ_cont : ContinuousAt (auxPhi σMin α M κ) r :=
    ((continuousOn_auxPhi hκ_int) r hr.le).continuousAt (Ici_mem_nhds hr)
  have hd1 := hasDerivAt_integral_min_right hr hr1
    (fun _ hu ↦
      intervalIntegrable_auxVarphi_inv' (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hu)
    (hφ_cont.inv₀ (auxVarphi_pos σMin α M κ r).ne')
  have hd2 := hasDerivAt_integral_min_right hr hr2
    (fun _ hu ↦
      intervalIntegrable_auxPhi_div_auxVarphi' (σMin := σMin) (α := α) (M := M) hκ_int le_rfl hu)
    (hΦ_cont.div hφ_cont (auxVarphi_pos σMin α M κ r).ne')
  have hsub := ((hasDerivAt_const r (1 : ℝ)).sub (hd1.const_mul (auxXi σMin α M R₁ κ / 4))).sub
    (hd2.const_mul (auxBeta σMin α M R₂ κ / 4))
  convert hsub using 1
  ring

/-- First derivative of `auxF σMin α M R₁ R₂ κ` on `(0, R₂)`. -/
theorem hasDerivAt_auxF_of_lt (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {r : ℝ} (hr0 : 0 < r) (hr2 : r < R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    HasDerivAt (auxF σMin α M R₁ R₂ κ)
      (auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r) r := by
  rw [auxF_def]
  have hcont : ContinuousAt (fun s ↦ auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s) r :=
    (((continuousOn_auxVarphi hκ_int).mul
      (continuousOn_auxG hR₁ hR₂ hκ_int)) r hr0.le).continuousAt (Ici_mem_nhds hr0)
  have h := hasDerivAt_integral_min_right hr0 hr2.ne
    (fun _ hu ↦ intervalIntegrable_auxVarphi_mul_auxG hR₁ hR₂ hκ_int le_rfl hu) hcont
  simpa [hr2] using h

/-- `deriv (auxF σMin α M R₁ R₂ κ) r = auxVarphi ... r * auxG ... r` on `(0, R₂)`. -/
theorem deriv_auxF_of_lt (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {r : ℝ} (hr0 : 0 < r) (hr2 : r < R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) :
    deriv (auxF σMin α M R₁ R₂ κ) r = auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r :=
  (hasDerivAt_auxF_of_lt hR₁ hR₂ hr0 hr2 hκ_int).deriv

/-- First derivative of `auxF σMin α M R₁ R₂ κ` vanishes on `(R₂, ∞)`. -/
theorem hasDerivAt_auxF_of_gt (σMin α M R₁ : ℝ) {R₂ r : ℝ} (hr2 : R₂ < r) (κ : ℝ → ℝ) :
    HasDerivAt (auxF σMin α M R₁ R₂ κ) 0 r := by
  have hev : auxF σMin α M R₁ R₂ κ =ᶠ[𝓝 r] fun _ ↦ auxF σMin α M R₁ R₂ κ R₂ := by
    filter_upwards [Ioi_mem_nhds hr2] with u hu
    exact auxF_eq_of_ge σMin α M R₁ hu.le κ
  exact (hasDerivAt_const r (auxF σMin α M R₁ R₂ κ R₂)).congr_of_eventuallyEq hev

/-- `deriv (auxF σMin α M R₁ R₂ κ) r = 0` on `(R₂, ∞)`. -/
theorem deriv_auxF_of_gt (σMin α M R₁ : ℝ) {R₂ r : ℝ} (hr2 : R₂ < r) (κ : ℝ → ℝ) :
    deriv (auxF σMin α M R₁ R₂ κ) r = 0 :=
  (hasDerivAt_auxF_of_gt σMin α M R₁ hr2 κ).deriv

/-- Second derivative of `auxF σMin α M R₁ R₂ κ` vanishes on `(R₂, ∞)`. -/
theorem deriv_deriv_auxF_of_gt (σMin α M R₁ : ℝ) {R₂ r : ℝ} (hr2 : R₂ < r) (κ : ℝ → ℝ) :
    deriv (deriv (auxF σMin α M R₁ R₂ κ)) r = 0 := by
  have hev : deriv (auxF σMin α M R₁ R₂ κ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hr2] with u hu
    exact deriv_auxF_of_gt σMin α M R₁ hu κ
  rw [hev.deriv_eq, deriv_const]

/-- Second-derivative formula (`eq:fsecond`, `appendixGen.tex:24`) on `(0, R₂) \ {R₁}` at any
continuity point `r` of `κ`:
`f''(r) = -h'(r) f'(r) - (ξ / 4) 𝟙_{r < R₁} - (β / 4) Φ(r) 𝟙_{r < R₂}`. -/
theorem deriv_deriv_auxF (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ R₁)
    (hr2 : r < R₂) (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    deriv (deriv (auxF σMin α M R₁ R₂ κ)) r =
      -deriv (auxH σMin α M κ) r * deriv (auxF σMin α M R₁ R₂ κ) r -
        (auxXi σMin α M R₁ κ / 4) * (if r < R₁ then 1 else 0) -
        (auxBeta σMin α M R₂ κ / 4) * auxPhi σMin α M κ r * (if r < R₂ then 1 else 0) := by
  have hev :
      deriv (auxF σMin α M R₁ R₂ κ) =ᶠ[𝓝 r]
        fun u ↦ auxVarphi σMin α M κ u * auxG σMin α M R₁ R₂ κ u := by
    filter_upwards [Ioo_mem_nhds hr0 hr2] with u hu
    exact deriv_auxF_of_lt hR₁ hR₂ hu.1 hu.2 hκ_int
  have hφ := hasDerivAt_auxVarphi (σMin := σMin) (α := α) (M := M) hr0 hκ_int hκr
  have hg := hasDerivAt_auxG (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂)
    hr0 hr1 hr2.ne hκ_int
  rw [hev.deriv_eq]
  change deriv (auxVarphi σMin α M κ * auxG σMin α M R₁ R₂ κ) r = _
  rw [(hφ.mul hg).deriv, deriv_auxF_of_lt hR₁ hR₂ hr0 hr2 hκ_int]
  have hφ_ne : auxVarphi σMin α M κ r ≠ 0 := (auxVarphi_pos σMin α M κ r).ne'
  have hcancel1 : auxVarphi σMin α M κ r * (auxVarphi σMin α M κ r)⁻¹ = 1 :=
    mul_inv_cancel₀ hφ_ne
  have hcancel2 :
      auxVarphi σMin α M κ r * (auxPhi σMin α M κ r / auxVarphi σMin α M κ r) =
        auxPhi σMin α M κ r :=
    mul_div_cancel₀ _ hφ_ne
  calc
    -deriv (auxH σMin α M κ) r * auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r +
        auxVarphi σMin α M κ r *
          (-(auxXi σMin α M R₁ κ / 4) * (auxVarphi σMin α M κ r)⁻¹ *
              (if r < R₁ then 1 else 0) -
            (auxBeta σMin α M R₂ κ / 4) * (auxPhi σMin α M κ r / auxVarphi σMin α M κ r) *
              (if r < R₂ then 1 else 0))
      = -deriv (auxH σMin α M κ) r * (auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r) -
          (auxXi σMin α M R₁ κ / 4) * (auxVarphi σMin α M κ r * (auxVarphi σMin α M κ r)⁻¹) *
            (if r < R₁ then 1 else 0) -
          (auxBeta σMin α M R₂ κ / 4) *
            (auxVarphi σMin α M κ r * (auxPhi σMin α M κ r / auxVarphi σMin α M κ r)) *
            (if r < R₂ then 1 else 0) := by ring
    _ = -deriv (auxH σMin α M κ) r * (auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r) -
          (auxXi σMin α M R₁ κ / 4) * (if r < R₁ then 1 else 0) -
          (auxBeta σMin α M R₂ κ / 4) * auxPhi σMin α M κ r * (if r < R₂ then 1 else 0) := by
        rw [hcancel1, hcancel2, mul_one]

/-- Nonpositivity `deriv (deriv (auxF ...)) r ≤ 0` for all `r > 0`, `r ≠ R₁`, `r ≠ R₂` where `κ`
is continuous (`appendixGen.tex:26`). -/
theorem deriv_deriv_auxF_nonpos (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hκ_nonneg : ∀ s > 0, 0 ≤ κ s) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ R₁) (hr2 : r ≠ R₂)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hκr : ContinuousAt κ r) :
    deriv (deriv (auxF σMin α M R₁ R₂ κ)) r ≤ 0 := by
  rcases lt_or_gt_of_ne hr2 with hlt | hgt
  · rw [deriv_deriv_auxF hR₁.le hR₂.le hr0 hr1 hlt hκ_int hκr,
      deriv_auxF_of_lt hR₁.le hR₂.le hr0 hlt hκ_int]
    have hh' := deriv_auxH_nonneg (σMin := σMin) hα hM hκ_nonneg hr0 hκ_int hκr
    have hφ := (auxVarphi_pos σMin α M κ r).le
    have hg : (0 : ℝ) ≤ auxG σMin α M R₁ R₂ κ r :=
      (by positivity : (0 : ℝ) ≤ 1 / 2).trans
        (auxG_ge_half hα hM hR₁ hR₂ hκ_nonneg hκ_int hr0.le)
    have hxi : 0 ≤ auxXi σMin α M R₁ κ := (auxXi_pos hα hM hR₁ hκ_nonneg hκ_int).le
    have hbeta : 0 ≤ auxBeta σMin α M R₂ κ := (auxBeta_pos hα hM hR₂ hκ_nonneg hκ_int).le
    have hΦ := auxPhi_nonneg σMin α M κ hr0.le
    have hi1 : (0 : ℝ) ≤ if r < R₁ then 1 else 0 := by split_ifs <;> norm_num
    have hi2 : (0 : ℝ) ≤ if r < R₂ then 1 else 0 := by split_ifs <;> norm_num
    have ht1 :
        0 ≤ deriv (auxH σMin α M κ) r * (auxVarphi σMin α M κ r * auxG σMin α M R₁ R₂ κ r) :=
      mul_nonneg hh' (mul_nonneg hφ hg)
    have ht2 : 0 ≤ (auxXi σMin α M R₁ κ / 4) * (if r < R₁ then 1 else 0) := by positivity
    have ht3 :
        0 ≤ (auxBeta σMin α M R₂ κ / 4) * auxPhi σMin α M κ r * (if r < R₂ then 1 else 0) := by
      positivity
    linarith
  · rw [deriv_deriv_auxF_of_gt σMin α M R₁ hgt κ]

end ConcaveRadialProfile

end Papers.arxiv_2109_12198
