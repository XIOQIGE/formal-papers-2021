/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.LogPowMul

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weighted Supremum Norms, Growth Factors, and Lifespan Gauges

Spacetime weight functions, weighted `L^∞` norms and Hölder interpolation, growth factors `D(T)`
and `E(T)`, and sharp lifespan scale gauges `lifespanNonZeroBound` and `lifespanZeroBound`
together with their small-amplitude separation for 1D weighted semilinear wave equations.

## Main declarations

* `Papers.arxiv_2103_08156.weightFn`, `Papers.arxiv_2103_08156.weightedSupNorm`,
  `Papers.arxiv_2103_08156.holder_weightedSupNorm`.
* `Papers.arxiv_2103_08156.factorD`, `Papers.arxiv_2103_08156.factorE`.
* `Papers.arxiv_2103_08156.lifespanNonZeroBound`, `Papers.arxiv_2103_08156.lifespanZeroBound`,
  `Papers.arxiv_2103_08156.exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound`.

## Source correspondence

* `main.tex`:
  - Section 1 (``, ``, ``,
    ``): `lifespanNonZeroBound`, `lifespanZeroBound`,
    `exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound`.
  - Section 3 (``, ``, ``, ``):
    `weightFn`, `weightedSupNorm`, `holder_weightedSupNorm`, `factorD`, `factorE`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Filter Set
open scoped Topology

/-! ### Section 5: Section 3 weight function, weighted `L^∞` norm, Hölder inequality, `D`, `E` -/

/-- The spacetime weight `w(r, t)` used for the weighted `L^∞` iteration space. -/
def weightFn (a R t r : ℝ) : ℝ :=
  if a < 0 then (t + r + 3 * R) ^ a else if a = 0 then (Real.log (t + r + 3 * R))⁻¹ else 1

theorem weightFn_def (a R t r : ℝ) : weightFn a R t r =
    if a < 0 then (t + r + 3 * R) ^ a else if a = 0 then (Real.log (t + r + 3 * R))⁻¹ else 1 := by
  rfl
/-- Evaluation of `weightFn` in the sub-critical decay regime `a < 0`. -/
theorem weightFn_of_lt {a : ℝ} (ha : a < 0) (R t r : ℝ) :
    weightFn a R t r = (t + r + 3 * R) ^ a := by simp [weightFn_def, ha]
/-- Evaluation of `weightFn` in the critical regime `a = 0`. -/
theorem weightFn_of_zero {a : ℝ} (ha : a = 0) (R t r : ℝ) :
    weightFn a R t r = (Real.log (t + r + 3 * R))⁻¹ := by simp [weightFn_def, ha]
/-- Evaluation of `weightFn` in the super-critical regime `0 < a`. -/
theorem weightFn_of_gt {a : ℝ} (ha : 0 < a) (R t r : ℝ) :
    weightFn a R t r = 1 := by simp [weightFn_def, not_lt_of_gt ha, ha.ne']

/-- Strict positivity of `weightFn a R t r` when `1 ≤ R`, `0 ≤ t`, and `0 ≤ r`. -/
theorem weightFn_pos {a R t r : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 < weightFn a R t r := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [weightFn_of_lt ha]; exact Real.rpow_pos_of_pos (by linarith) a
  · rw [weightFn_of_zero rfl]; exact inv_pos.mpr (Real.log_pos (by linarith))
  · rw [weightFn_of_gt ha]; exact zero_lt_one

/-- Joint continuity of `(t, x) ↦ weightFn a R t |x|` on `[0, ∞) × ℝ` for `1 ≤ R`. -/
theorem continuousOn_weightFn_abs {a R : ℝ} (hR : 1 ≤ R) :
    ContinuousOn (fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2|) (Ici 0 ×ˢ univ) := by
  have hsum : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + |p.2| + 3 * R) (Ici 0 ×ˢ univ) :=
    (continuousOn_fst.add (continuous_abs.comp continuous_snd).continuousOn).add continuousOn_const
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp_rw [weightFn_of_lt ha]
    exact hsum.rpow_const fun p hp ↦ Or.inl (by linarith [mem_Ici.mp hp.1, abs_nonneg p.2])
  · simp_rw [weightFn_of_zero rfl]
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (p.1 + |p.2| + 3 * R)) (Ici 0 ×ˢ univ) :=
      Real.continuousOn_log.comp hsum fun p hp ↦
        (by linarith [mem_Ici.mp hp.1, abs_nonneg p.2] : p.1 + |p.2| + 3 * R ≠ 0)
    exact hlog.inv₀ fun p hp ↦ (Real.log_pos (by linarith [mem_Ici.mp hp.1, abs_nonneg p.2])).ne'
  · simp_rw [weightFn_of_gt ha]; exact continuousOn_const

/-- Antitonicity of `weightFn a R t r` in `t + r` on `t ≥ 0, r ≥ 0` (`1 ≤ R`). -/
theorem weightFn_antitone_sum {a R t₁ r₁ t₂ r₂ : ℝ} (hR : 1 ≤ R) (ht₁ : 0 ≤ t₁) (hr₁ : 0 ≤ r₁)
    (hle : t₁ + r₁ ≤ t₂ + r₂) : weightFn a R t₂ r₂ ≤ weightFn a R t₁ r₁ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [weightFn_of_lt ha, weightFn_of_lt ha]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) ha.le
  · rw [weightFn_of_zero rfl, weightFn_of_zero rfl]
    exact inv_anti₀ (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by linarith))
  · rw [weightFn_of_gt ha, weightFn_of_gt ha]

/-- Uniform positive lower bound for `weightFn a R t |x|` on `[0, T] × [-(T + R), T + R]`. -/
theorem exists_pos_le_weightFn_on_cone {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    ∃ c > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ T + R → c ≤ weightFn a R t |x| :=
  ⟨weightFn a R T (T + R), weightFn_pos hR hT (by linarith), fun t ht x hx ↦
    weightFn_antitone_sum hR ht.1 (abs_nonneg x) (by linarith [ht.2])⟩

/-- The weighted supremum norm `‖U‖ = sup_{(t, x) ∈ [0, T] × ℝ} w(|x|, t) |U(t, x)|`. -/
def weightedSupNorm (a R T : ℝ) (U : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2| * |U p.1 p.2|) '' (Set.Icc 0 T ×ˢ Set.univ))

theorem weightedSupNorm_def (a R T : ℝ) (U : ℝ → ℝ → ℝ) :
    weightedSupNorm a R T U =
      sSup ((fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2| * |U p.1 p.2|) ''
        (Set.Icc 0 T ×ˢ Set.univ)) := by rfl

/-- Boundedness above of weighted values of a continuous cone-supported function `U`. -/
theorem bddAbove_weightedSupNorm_image {a R T : ℝ} (hR : 1 ≤ R) {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0) :
    BddAbove ((fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2| * |U p.1 p.2|) '' (Icc 0 T ×ˢ univ)) := by
  have hw_K : ContinuousOn (fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2|)
      (Icc 0 T ×ˢ Icc (-(T + R)) (T + R)) :=
    (continuousOn_weightFn_abs hR).mono fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩
  have hU_K : ContinuousOn (fun p : ℝ × ℝ ↦ |U p.1 p.2|)
      (Icc 0 T ×ˢ Icc (-(T + R)) (T + R)) :=
    hU.abs.mono fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hw_K.mul hU_K)
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
  dsimp only
  by_cases hx : |x| ≤ T + R
  · exact (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hM (t, x) ⟨ht, abs_le.mp hx⟩).trans (le_max_left _ _))
  · push Not at hx
    rw [hsupp t ht x (by linarith [ht.2]), abs_zero, mul_zero]; exact le_max_right _ _

/-- Nonnegativity of `weightedSupNorm a R T U` for `0 ≤ T` and `1 ≤ R`. -/
theorem weightedSupNorm_nonneg {a R T : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) (U : ℝ → ℝ → ℝ) :
    0 ≤ weightedSupNorm a R T U := by
  rw [weightedSupNorm_def]
  let S := (fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2| * |U p.1 p.2|) '' (Icc 0 T ×ˢ univ)
  by_cases hbdd : BddAbove S
  · exact (mul_nonneg (weightFn_pos hR le_rfl (abs_nonneg 0)).le (abs_nonneg _)).trans
      (le_csSup hbdd ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ 0⟩, rfl⟩)
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

@[simp] theorem weightedSupNorm_zero {a R T : ℝ} (hT : 0 ≤ T) :
    weightedSupNorm a R T 0 = 0 := by
  rw [weightedSupNorm_def]
  have hne : (Icc 0 T ×ˢ (univ : Set ℝ)).Nonempty := ⟨(0, 0), ⟨le_rfl, hT⟩, mem_univ 0⟩
  have himg : ((fun p : ℝ × ℝ ↦ weightFn a R p.1 |p.2| * |(0 : ℝ → ℝ → ℝ) p.1 p.2|) ''
      (Icc 0 T ×ˢ univ)) = {0} := by simpa using hne.image_const (0 : ℝ)
  rw [himg, csSup_singleton]

/-- Upper bound criterion for `weightedSupNorm` when `0 ≤ T`. -/
theorem weightedSupNorm_le_of_forall_le {a R T M : ℝ} (hT : 0 ≤ T) {U : ℝ → ℝ → ℝ}
    (hle : ∀ t ∈ Icc 0 T, ∀ x : ℝ, weightFn a R t |x| * |U t x| ≤ M) :
    weightedSupNorm a R T U ≤ M := by
  rw [weightedSupNorm_def]
  refine csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ 0⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩; exact hle t ht x

/-- Pointwise bound `weightFn a R t |x| * |U t x| ≤ weightedSupNorm a R T U`. -/
theorem mul_abs_le_weightedSupNorm {a R T : ℝ} (hR : 1 ≤ R) {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hsupp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → U s y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    weightFn a R t |x| * |U t x| ≤ weightedSupNorm a R T U :=
  le_csSup (bddAbove_weightedSupNorm_image hR hU hsupp)
    ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩

/-- Pointwise bound `|U t x| ≤ weightedSupNorm a R T U * (weightFn a R t |x|)⁻¹`. -/
theorem abs_le_weightedSupNorm_mul_inv {a R T : ℝ} (hR : 1 ≤ R) {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hsupp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → U s y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |U t x| ≤ weightedSupNorm a R T U * (weightFn a R t |x|)⁻¹ := by
  rw [le_mul_inv_iff₀ (weightFn_pos hR ht.1 (abs_nonneg x)), mul_comm]
  exact mul_abs_le_weightedSupNorm hR hU hsupp ht x

@[simp] theorem weightedSupNorm_neg (a R T : ℝ) (U : ℝ → ℝ → ℝ) :
    weightedSupNorm a R T (-U) = weightedSupNorm a R T U := by
  simp [weightedSupNorm_def]

/-- Monotonicity of `weightedSupNorm` under pointwise modulus domination. -/
theorem weightedSupNorm_mono {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) {U V : ℝ → ℝ → ℝ}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ))
    (hV_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → V t x = 0)
    (hle : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |U t x| ≤ |V t x|) :
    weightedSupNorm a R T U ≤ weightedSupNorm a R T V :=
  weightedSupNorm_le_of_forall_le hT fun t ht x ↦
    (mul_le_mul_of_nonneg_left (hle t ht x) (weightFn_pos hR ht.1 (abs_nonneg x)).le).trans
      (mul_abs_le_weightedSupNorm hR hV hV_supp ht x)

/-- Triangle inequality for `weightedSupNorm` on continuous cone-supported fields. -/
theorem weightedSupNorm_add_le {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) {U V : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hU_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0)
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ))
    (hV_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → V t x = 0) :
    weightedSupNorm a R T (U + V) ≤ weightedSupNorm a R T U + weightedSupNorm a R T V :=
  weightedSupNorm_le_of_forall_le hT fun t ht x ↦ by
    have hw : 0 ≤ weightFn a R t |x| := (weightFn_pos hR ht.1 (abs_nonneg x)).le
    calc weightFn a R t |x| * |U t x + V t x|
        ≤ weightFn a R t |x| * (|U t x| + |V t x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ = weightFn a R t |x| * |U t x| + weightFn a R t |x| * |V t x| := mul_add _ _ _
      _ ≤ weightedSupNorm a R T U + weightedSupNorm a R T V :=
        add_le_add (mul_abs_le_weightedSupNorm hR hU hU_supp ht x)
          (mul_abs_le_weightedSupNorm hR hV hV_supp ht x)

/-- Scalar multiplication bound for `weightedSupNorm`. -/
theorem weightedSupNorm_const_mul_le {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (c : ℝ)
    {U : ℝ → ℝ → ℝ} (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hU_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0) :
    weightedSupNorm a R T (fun t x ↦ c * U t x) ≤ |c| * weightedSupNorm a R T U :=
  weightedSupNorm_le_of_forall_le hT fun t ht x ↦ by
    calc weightFn a R t |x| * |c * U t x|
        = |c| * (weightFn a R t |x| * |U t x|) := by rw [abs_mul]; ring
      _ ≤ |c| * weightedSupNorm a R T U :=
        mul_le_mul_of_nonneg_left (mul_abs_le_weightedSupNorm hR hU hU_supp ht x) (abs_nonneg c)

/-- **Weighted `L^∞` Hölder interpolation inequality** (`0 ≤ θ ≤ 1`, `0 ≤ T`, `1 ≤ R`). -/
theorem holder_weightedSupNorm {a R T θ : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) {U V : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hU_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0)
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ))
    (hV_supp : ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → V t x = 0) :
    weightedSupNorm a R T (fun t x ↦ |U t x| ^ θ * |V t x| ^ (1 - θ)) ≤
      (weightedSupNorm a R T U) ^ θ * (weightedSupNorm a R T V) ^ (1 - θ) := by
  refine weightedSupNorm_le_of_forall_le hT fun t ht x ↦ ?_
  let w : ℝ := weightFn a R t |x|
  have hw : 0 < w := weightFn_pos hR ht.1 (abs_nonneg x)
  have hw_split : w = w ^ θ * w ^ (1 - θ) := by
    rw [← Real.rpow_add hw, add_sub_cancel, Real.rpow_one]
  have habs_nn : 0 ≤ |U t x| ^ θ * |V t x| ^ (1 - θ) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  change w * |(|U t x| ^ θ * |V t x| ^ (1 - θ))| ≤ _
  rw [abs_of_nonneg habs_nn, hw_split,
    show (w ^ θ * w ^ (1 - θ)) * (|U t x| ^ θ * |V t x| ^ (1 - θ)) =
      (w ^ θ * |U t x| ^ θ) * (w ^ (1 - θ) * |V t x| ^ (1 - θ)) by ring,
    ← Real.mul_rpow hw.le (abs_nonneg _), ← Real.mul_rpow hw.le (abs_nonneg _)]
  exact mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg hw.le (abs_nonneg _))
      (mul_abs_le_weightedSupNorm hR hU hU_supp ht x) hθ₀)
    (Real.rpow_le_rpow (mul_nonneg hw.le (abs_nonneg _))
      (mul_abs_le_weightedSupNorm hR hV hV_supp ht x) (sub_nonneg.mpr hθ₁))
    (Real.rpow_nonneg (mul_nonneg hw.le (abs_nonneg _)) _)
    (Real.rpow_nonneg (weightedSupNorm_nonneg hT hR U) _)

/-- The linear-forcing growth factor `D(T)` in the weighted a priori estimates. -/
def factorD (a R T : ℝ) : ℝ :=
  if a < 0 then (T + 2 * R) ^ (-a) else if a = 0 then Real.log (T + 3 * R) else 1

theorem factorD_def (a R T : ℝ) : factorD a R T =
    if a < 0 then (T + 2 * R) ^ (-a) else if a = 0 then Real.log (T + 3 * R) else 1 := by rfl
/-- Evaluation of `factorD` in the sub-critical regime `a < 0`. -/
theorem factorD_of_lt {a : ℝ} (ha : a < 0) (R T : ℝ) :
    factorD a R T = (T + 2 * R) ^ (-a) := by simp [factorD_def, ha]
/-- Evaluation of `factorD` in the critical regime `a = 0`. -/
theorem factorD_of_zero {a : ℝ} (ha : a = 0) (R T : ℝ) :
    factorD a R T = Real.log (T + 3 * R) := by simp [factorD_def, ha]
/-- Evaluation of `factorD` in the super-critical regime `0 < a`. -/
theorem factorD_of_gt {a : ℝ} (ha : 0 < a) (R T : ℝ) :
    factorD a R T = 1 := by simp [factorD_def, not_lt_of_gt ha, ha.ne']

/-- Lower bound `1 ≤ factorD a R T` for `1 ≤ R` and `0 ≤ T`. -/
theorem one_le_factorD {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) : 1 ≤ factorD a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [factorD_of_lt ha]; exact Real.one_le_rpow (by linarith) (by linarith)
  · rw [factorD_of_zero rfl]; simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))
  · rw [factorD_of_gt ha]

/-- Strict positivity of `factorD a R T` when `1 ≤ R` and `0 ≤ T`. -/
theorem factorD_pos {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) : 0 < factorD a R T :=
  zero_lt_one.trans_le (one_le_factorD hR hT)

/-- The nonlinear Duhamel growth factor `E(T)` in the weighted a priori estimates. -/
def factorE (p a R T : ℝ) : ℝ :=
  if a < 0 then (T + 2 * R) ^ (1 - p * a)
  else if a = 0 then (T + R) * (Real.log (T + 3 * R)) ^ p else T + R

theorem factorE_def (p a R T : ℝ) : factorE p a R T =
    if a < 0 then (T + 2 * R) ^ (1 - p * a)
    else if a = 0 then (T + R) * (Real.log (T + 3 * R)) ^ p else T + R := by rfl
/-- Evaluation of `factorE` in the sub-critical regime `a < 0`. -/
theorem factorE_of_lt {a : ℝ} (ha : a < 0) (p R T : ℝ) :
    factorE p a R T = (T + 2 * R) ^ (1 - p * a) := by simp [factorE_def, ha]
/-- Evaluation of `factorE` in the critical regime `a = 0`. -/
theorem factorE_of_zero {a : ℝ} (ha : a = 0) (p R T : ℝ) :
    factorE p a R T = (T + R) * (Real.log (T + 3 * R)) ^ p := by simp [factorE_def, ha]
/-- Evaluation of `factorE` in the super-critical regime `0 < a`. -/
theorem factorE_of_gt {a : ℝ} (ha : 0 < a) (p R T : ℝ) :
    factorE p a R T = T + R := by simp [factorE_def, not_lt_of_gt ha, ha.ne']

/-- Lower bound `1 ≤ factorE p a R T` for `0 ≤ p`, `1 ≤ R`, and `0 ≤ T`. -/
theorem one_le_factorE {p a R T : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    1 ≤ factorE p a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [factorE_of_lt ha]; exact Real.one_le_rpow (by linarith) (by nlinarith)
  · rw [factorE_of_zero rfl]
    have hlog : 1 ≤ Real.log (T + 3 * R) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))
    nlinarith [Real.one_le_rpow hlog hp]
  · rw [factorE_of_gt ha]; linarith

/-- Strict positivity of `factorE p a R T` when `1 ≤ R` and `0 ≤ T`. -/
theorem factorE_pos {p a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) : 0 < factorE p a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [factorE_of_lt ha]; exact Real.rpow_pos_of_pos (by linarith) _
  · rw [factorE_of_zero rfl]; exact mul_pos (by linarith)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) p)
  · rw [factorE_of_gt ha]; linarith

/-! ### Section 6: Lifespan gauges and asymptotic comparison -/

/-- Sharp lifespan scale gauge for nonzero total initial velocity (`∫ g ≠ 0`). -/
def lifespanNonZeroBound (p a c ε : ℝ) : ℝ :=
  if a < 0 then c * ε ^ (-(p - 1) / (1 - a))
  else if a = 0 then Real.invMulLogPow 1 (c * ε ^ (-(p - 1))) else c * ε ^ (-(p - 1))

theorem lifespanNonZeroBound_def (p a c ε : ℝ) : lifespanNonZeroBound p a c ε =
    if a < 0 then c * ε ^ (-(p - 1) / (1 - a))
    else if a = 0 then Real.invMulLogPow 1 (c * ε ^ (-(p - 1))) else c * ε ^ (-(p - 1)) := by rfl
/-- Evaluation of `lifespanNonZeroBound` in the sub-critical regime `a < 0`. -/
theorem lifespanNonZeroBound_of_lt {a : ℝ} (ha : a < 0) (p c ε : ℝ) :
    lifespanNonZeroBound p a c ε = c * ε ^ (-(p - 1) / (1 - a)) := by
  simp [lifespanNonZeroBound_def, ha]
/-- Evaluation of `lifespanNonZeroBound` in the critical regime `a = 0`. -/
theorem lifespanNonZeroBound_of_zero {a : ℝ} (ha : a = 0) (p c ε : ℝ) :
    lifespanNonZeroBound p a c ε = Real.invMulLogPow 1 (c * ε ^ (-(p - 1))) := by
  simp [lifespanNonZeroBound_def, ha]
/-- Evaluation of `lifespanNonZeroBound` in the super-critical regime `0 < a`. -/
theorem lifespanNonZeroBound_of_gt {a : ℝ} (ha : 0 < a) (p c ε : ℝ) :
    lifespanNonZeroBound p a c ε = c * ε ^ (-(p - 1)) := by
  simp [lifespanNonZeroBound_def, not_lt_of_gt ha, ha.ne']

/-- Sharp lifespan scale gauge for zero total initial velocity (`∫ g = 0`). -/
def lifespanZeroBound (p a c ε : ℝ) : ℝ :=
  if a < 0 then c * ε ^ (-p * (p - 1) / (1 - p * a))
  else if a = 0 then Real.invMulLogPow p (c * ε ^ (-p * (p - 1))) else c * ε ^ (-p * (p - 1))

theorem lifespanZeroBound_def (p a c ε : ℝ) : lifespanZeroBound p a c ε =
    if a < 0 then c * ε ^ (-p * (p - 1) / (1 - p * a))
    else if a = 0 then Real.invMulLogPow p (c * ε ^ (-p * (p - 1)))
    else c * ε ^ (-p * (p - 1)) := by rfl
/-- Evaluation of `lifespanZeroBound` in the sub-critical regime `a < 0`. -/
theorem lifespanZeroBound_of_lt {a : ℝ} (ha : a < 0) (p c ε : ℝ) :
    lifespanZeroBound p a c ε = c * ε ^ (-p * (p - 1) / (1 - p * a)) := by
  simp [lifespanZeroBound_def, ha]
/-- Evaluation of `lifespanZeroBound` in the critical regime `a = 0`. -/
theorem lifespanZeroBound_of_zero {a : ℝ} (ha : a = 0) (p c ε : ℝ) :
    lifespanZeroBound p a c ε = Real.invMulLogPow p (c * ε ^ (-p * (p - 1))) := by
  simp [lifespanZeroBound_def, ha]
/-- Evaluation of `lifespanZeroBound` in the super-critical regime `0 < a`. -/
theorem lifespanZeroBound_of_gt {a : ℝ} (ha : 0 < a) (p c ε : ℝ) :
    lifespanZeroBound p a c ε = c * ε ^ (-p * (p - 1)) := by
  simp [lifespanZeroBound_def, not_lt_of_gt ha, ha.ne']

private def gaugeAux (q μ κ a c ε : ℝ) : ℝ :=
  if a < 0 then c * ε ^ μ else if a = 0 then Real.invMulLogPow q (c * ε ^ κ) else c * ε ^ κ

private lemma gaugeAux_pos {q μ κ a c ε : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hε : 0 < ε) :
    0 < gaugeAux q μ κ a c ε := by
  dsimp [gaugeAux]; split_ifs
  · exact mul_pos hc (Real.rpow_pos_of_pos hε _)
  · exact Real.invMulLogPow_pos hq (mul_pos hc (Real.rpow_pos_of_pos hε _))
  · exact mul_pos hc (Real.rpow_pos_of_pos hε _)

private lemma gaugeAux_mono_const {q μ κ a c₁ c₂ ε : ℝ} (hq : 0 ≤ q) (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) (hε : 0 < ε) : gaugeAux q μ κ a c₁ ε ≤ gaugeAux q μ κ a c₂ ε := by
  dsimp [gaugeAux]; split_ifs
  · exact mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hε _).le
  · have hr : 0 ≤ ε ^ κ := (Real.rpow_pos_of_pos hε _).le
    exact Real.monoOn_invMulLogPow hq (mul_nonneg hc₁ hr) (mul_nonneg (hc₁.trans hc) hr)
      (mul_le_mul_of_nonneg_right hc hr)
  · exact mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hε _).le

private lemma gaugeAux_antitone_eps {q μ κ a c ε₁ ε₂ : ℝ} (hq : 0 ≤ q) (hμ : a < 0 → μ ≤ 0)
    (hκ : κ ≤ 0) (hc : 0 ≤ c) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    gaugeAux q μ κ a c ε₂ ≤ gaugeAux q μ κ a c ε₁ := by
  dsimp [gaugeAux]; split_ifs with ha
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε₁ hε (hμ ha)) hc
  · exact Real.monoOn_invMulLogPow hq
      (mul_nonneg hc (Real.rpow_pos_of_pos (hε₁.trans_le hε) _).le)
      (mul_nonneg hc (Real.rpow_pos_of_pos hε₁ _).le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε₁ hε hκ) hc)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε₁ hε hκ) hc

/-- Strict positivity of `lifespanNonZeroBound p a c ε` for `0 < c` and `0 < ε`. -/
theorem lifespanNonZeroBound_pos {p a c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    0 < lifespanNonZeroBound p a c ε := gaugeAux_pos zero_le_one hc hε

/-- Strict positivity of `lifespanZeroBound p a c ε` for `0 ≤ p`, `0 < c`, and `0 < ε`. -/
theorem lifespanZeroBound_pos {p a c ε : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hε : 0 < ε) :
    0 < lifespanZeroBound p a c ε := gaugeAux_pos hp hc hε

/-- Monotonicity of `lifespanNonZeroBound p a c ε` in `c ≥ 0` (`0 < ε`). -/
theorem lifespanNonZeroBound_mono_const {p a c₁ c₂ ε : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hε : 0 < ε) : lifespanNonZeroBound p a c₁ ε ≤ lifespanNonZeroBound p a c₂ ε :=
  gaugeAux_mono_const zero_le_one hc₁ hc hε

/-- Monotonicity of `lifespanZeroBound p a c ε` in `c ≥ 0` (`0 ≤ p`, `0 < ε`). -/
theorem lifespanZeroBound_mono_const {p a c₁ c₂ ε : ℝ} (hp : 0 ≤ p) (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) (hε : 0 < ε) : lifespanZeroBound p a c₁ ε ≤ lifespanZeroBound p a c₂ ε :=
  gaugeAux_mono_const hp hc₁ hc hε

/-- Antitonicity of `lifespanNonZeroBound p a c ε` in `ε > 0` when `1 < p` and `0 ≤ c`. -/
theorem lifespanNonZeroBound_antitone_eps {p a c ε₁ ε₂ : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    lifespanNonZeroBound p a c ε₂ ≤ lifespanNonZeroBound p a c ε₁ :=
  gaugeAux_antitone_eps zero_le_one
    (fun ha ↦ (div_neg_of_neg_of_pos (by linarith) (by linarith)).le) (by linarith) hc hε₁ hε

/-- Antitonicity of `lifespanZeroBound p a c ε` in `ε > 0` when `1 < p` and `0 ≤ c`. -/
theorem lifespanZeroBound_antitone_eps {p a c ε₁ ε₂ : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    lifespanZeroBound p a c ε₂ ≤ lifespanZeroBound p a c ε₁ :=
  gaugeAux_antitone_eps (by linarith)
    (fun ha ↦ (div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)).le) (by nlinarith) hc hε₁ hε

private lemma exists_pos_rpow_scale_lt {α₁ α₂ c₁ c₂ : ℝ} (hα : α₁ < α₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → c₁ * ε ^ (-α₁) < c₂ * ε ^ (-α₂) := by
  let δ : ℝ := α₂ - α₁
  have hδ : 0 < δ := sub_pos.mpr hα
  have hratio : 0 < c₂ / (2 * c₁) := div_pos hc₂ (by positivity)
  let ε₀ : ℝ := (c₂ / (2 * c₁)) ^ (1 / δ)
  refine ⟨ε₀, Real.rpow_pos_of_pos hratio _, fun ε hε_pos hε_le ↦ ?_⟩
  have hε_δ : ε ^ δ ≤ c₂ / (2 * c₁) := by
    refine (Real.rpow_le_rpow hε_pos.le hε_le hδ.le).trans_eq ?_
    dsimp [ε₀]; rw [← Real.rpow_mul hratio.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hstrict : c₁ * ε ^ δ < c₂ := by
    have hmul := mul_le_mul_of_nonneg_left hε_δ hc₁.le
    have hsimpl : c₁ * (c₂ / (2 * c₁)) = c₂ / 2 := by field_simp [hc₁.ne']
    linarith
  rw [show (-α₁ : ℝ) = δ + (-α₂) by dsimp [δ]; ring, Real.rpow_add hε_pos, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hε_pos _)

/-- **Small-amplitude separation of lifespan scales**: for any `1 < p`, `a : ℝ`, and `c₁, c₂ > 0`,
there exists `ε₀ > 0` such that `lifespanNonZeroBound p a c₁ ε < lifespanZeroBound p a c₂ ε` for
all `0 < ε ≤ ε₀`. -/
theorem exists_pos_lifespanNonZeroBound_lt_lifespanZeroBound {p : ℝ} (hp : 1 < p) (a : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      lifespanNonZeroBound p a c₁ ε < lifespanZeroBound p a c₂ ε := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp_rw [lifespanNonZeroBound_of_lt ha, lifespanZeroBound_of_lt ha]
    have hlt : (p - 1) / (1 - a) < p * (p - 1) / (1 - p * a) := by
      rw [div_lt_div_iff₀ (by linarith) (by nlinarith)]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
    obtain ⟨ε₀, hε₀, hcmp⟩ := exists_pos_rpow_scale_lt hlt hc₁ hc₂
    refine ⟨ε₀, hε₀, fun ε hε hε_le ↦ ?_⟩
    have h := hcmp ε hε hε_le
    rwa [show -((p - 1) / (1 - a)) = -(p - 1) / (1 - a) by ring,
      show -(p * (p - 1) / (1 - p * a)) = -p * (p - 1) / (1 - p * a) by ring] at h
  · simp_rw [lifespanNonZeroBound_of_zero rfl, lifespanZeroBound_of_zero rfl]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    let ratio : ℝ := 2 * c₁ ^ p / c₂
    have hratio : 0 < ratio := div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc₁ p)) hc₂
    let S : ℝ := max 1 (ratio ^ (1 / (p - 1)))
    have hS_pos : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
    have hS_pow : ratio ≤ S ^ (p - 1) := by
      have hle : (ratio ^ (1 / (p - 1))) ^ (p - 1) ≤ S ^ (p - 1) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hratio _).le
          (le_max_right 1 (ratio ^ (1 / (p - 1)))) hp1.le
      rwa [← Real.rpow_mul hratio.le, one_div_mul_cancel hp1.ne', Real.rpow_one] at hle
    have hphiS : 0 < Real.mulLogPow 1 S := Real.mulLogPow_pos hS_pos
    let ε₀ : ℝ := (c₁ / Real.mulLogPow 1 S) ^ (1 / (p - 1))
    refine ⟨ε₀, Real.rpow_pos_of_pos (div_pos hc₁ hphiS) _, fun ε hε_pos hε_le ↦ ?_⟩
    have hε_pow : ε ^ (p - 1) ≤ c₁ / Real.mulLogPow 1 S := by
      refine (Real.rpow_le_rpow hε_pos.le hε_le hp1.le).trans_eq ?_
      dsimp [ε₀]
      rw [← Real.rpow_mul (div_pos hc₁ hphiS).le, one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hxi_ge : Real.mulLogPow 1 S ≤ c₁ * ε ^ (-(p - 1)) := by
      rw [Real.rpow_neg hε_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε_pos _)]
      linarith [(le_div_iff₀ hphiS).mp hε_pow]
    let s : ℝ := Real.invMulLogPow 1 (c₁ * ε ^ (-(p - 1)))
    have hxi_pos : 0 < c₁ * ε ^ (-(p - 1)) := mul_pos hc₁ (Real.rpow_pos_of_pos hε_pos _)
    have hs_ge : S ≤ s := (Real.le_invMulLogPow_iff zero_le_one hS_pos.le hxi_pos.le).mpr hxi_ge
    have hs_pos : 0 < s := hS_pos.trans_le hs_ge
    have hs_eq : s * Real.log (2 + s) = c₁ * ε ^ (-(p - 1)) := by
      have h := Real.mulLogPow_invMulLogPow (p := 1) zero_le_one hxi_pos.le
      rwa [Real.mulLogPow_one_left] at h
    have hsp_eq : s ^ p * (Real.log (2 + s)) ^ p = c₁ ^ p * ε ^ (-p * (p - 1)) := by
      rw [← Real.mul_rpow hs_pos.le (Real.log_pos (by linarith)).le, hs_eq,
        Real.mul_rpow hc₁.le (Real.rpow_pos_of_pos hε_pos _).le, ← Real.rpow_mul hε_pos.le]
      congr 2; ring
    have hs_pow_ge : ratio ≤ s ^ (p - 1) :=
      hS_pow.trans (Real.rpow_le_rpow hS_pos.le hs_ge hp1.le)
    have hsp_pos : 0 < s ^ (p - 1) := Real.rpow_pos_of_pos hs_pos _
    have hc_lt : c₁ ^ p / s ^ (p - 1) < c₂ := by
      rw [div_lt_iff₀ hsp_pos]
      linarith [(div_le_iff₀ hc₂).mp hs_pow_ge, Real.rpow_pos_of_pos hc₁ p]
    have hs_split : s ^ p = s * s ^ (p - 1) := by
      nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hs_pos, Real.rpow_one]
    have hpsi_lt : Real.mulLogPow p s < c₂ * ε ^ (-p * (p - 1)) := by
      rw [Real.mulLogPow_def,
        show s * (Real.log (2 + s)) ^ p = (s ^ p * (Real.log (2 + s)) ^ p) / s ^ (p - 1) by
          rw [hs_split]; field_simp [hsp_pos.ne'], hsp_eq, mul_div_right_comm]
      exact mul_lt_mul_of_pos_right hc_lt (Real.rpow_pos_of_pos hε_pos _)
    exact (Real.lt_invMulLogPow_iff (by linarith) hs_pos.le
      (mul_nonneg hc₂.le (Real.rpow_pos_of_pos hε_pos _).le)).mpr hpsi_lt
  · simp_rw [lifespanNonZeroBound_of_gt ha, lifespanZeroBound_of_gt ha]
    obtain ⟨ε₀, hε₀, hcmp⟩ := exists_pos_rpow_scale_lt
      (show p - 1 < p * (p - 1) by nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]) hc₁ hc₂
    refine ⟨ε₀, hε₀, fun ε hε hε_le ↦ ?_⟩
    have h := hcmp ε hε hε_le; rwa [show -(p * (p - 1)) = -p * (p - 1) by ring] at h


end Papers.arxiv_2103_08156
