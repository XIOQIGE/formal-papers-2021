module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2109_03399.CompositeFirstOrder

import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexample to Strong Parabolic Regularity in Proposition 3.2(ii)

This module constructs an explicit Euclidean counterexample showing that strong parabolic
regularity (exact attainment of the second subderivative by a parabolic subderivative,
`VariationalAnalysis.IsParabolicallyRegularAtFor`, Definition 2.6 of arXiv:2109.03399) does
not in general survive composition under the hypotheses of Proposition 3.2(ii) of Chieu,
Trang, and Tuan (arXiv:2109.03399).

Concretely, on `ℝ³` and `ℝ⁴` we define:
- `C := {x ∈ ℝ⁴ | x₁, x₂, x₃ ≥ 0, x₀² ≤ √(x₁ x₂) + x₃}`, a closed convex set containing `0`;
- `g(y) := dist(y, C)` (proper, continuous, convex, `1`-Lipschitz everywhere);
- `F(x₀, x₁, x₂) := (x₀, x₁, x₂, 0)` (continuous linear embedding);
- `ψ := g ∘ F`, `v̄ := (0, 0, -1) ∈ ∂ψ(0)`, and `ȳ := (0, 0, -1, 0) ∈ ∂g(0)`.

We verify `IsCompositeRep`, MSQC with constant `0`, uniqueness of the Lagrange multiplier
`y = ȳ`, parabolic epi-differentiability of `g` at `0` for every direction in `K_g(0, ȳ)`,
and strong parabolic regularity of `g` at `(0, ȳ)`, while proving that `ψ` fails to be
strongly parabolically regular at `(0, v̄)` along the critical direction `w = (1, 0, 0)`.

## Main Definitions
- `Papers.arxiv_2109_03399.counterexampleC`
- `Papers.arxiv_2109_03399.counterexampleG`
- `Papers.arxiv_2109_03399.counterexampleF`
- `Papers.arxiv_2109_03399.counterexamplePsi`
- `Papers.arxiv_2109_03399.counterexampleVBar`
- `Papers.arxiv_2109_03399.counterexampleYBar`

## Main Theorems
- `Papers.arxiv_2109_03399.counterexampleC_convex`
- `Papers.arxiv_2109_03399.counterexampleG_isParabolicallyRegular`
- `Papers.arxiv_2109_03399.counterexampleG_isParabolicallyEpiDiff`
- `Papers.arxiv_2109_03399.not_isParabolicallyRegularAtFor_counterexamplePsi`
- `Papers.arxiv_2109_03399.proposition_3_2_strong_parabolicRegularity_counterexample`

All proofs use standard Lean axioms only.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_03399

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### 1. Counterexample Definitions and Basic API -/

/-- The closed convex set `C ⊆ ℝ⁴` defined by
`{x | 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ (x 0) ^ 2 ≤ √(x 1 * x 2) + x 3}`. -/
def counterexampleC : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ (x 0) ^ 2 ≤ Real.sqrt (x 1 * x 2) + x 3}

/-- Definitional unfolding of `counterexampleC`. -/
theorem counterexampleC_def :
    counterexampleC =
      {x : EuclideanSpace ℝ (Fin 4) |
        0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ (x 0) ^ 2 ≤ Real.sqrt (x 1 * x 2) + x 3} := by rfl

/-- Membership characterization of `counterexampleC`. -/
@[simp]
theorem mem_counterexampleC_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ counterexampleC ↔
      0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ (x 0) ^ 2 ≤ Real.sqrt (x 1 * x 2) + x 3 := by rfl

/-- The outer convex function `g(y) := dist(y, C)` as an extended-real-valued function on `ℝ⁴`. -/
def counterexampleG : EuclideanSpace ℝ (Fin 4) → EReal :=
  fun y ↦ (Metric.infDist y counterexampleC : EReal)

/-- Definitional unfolding of `counterexampleG`. -/
theorem counterexampleG_def :
    counterexampleG = fun y ↦ (Metric.infDist y counterexampleC : EReal) := by rfl

/-- Pointwise evaluation of `counterexampleG`. -/
@[simp]
theorem counterexampleG_apply (y : EuclideanSpace ℝ (Fin 4)) :
    counterexampleG y = (Metric.infDist y counterexampleC : EReal) := by rfl

/-- The linear embedding `F : ℝ³ →L[ℝ] ℝ⁴` given by `(x 0, x 1, x 2) ↦ (x 0, x 1, x 2, 0)`. -/
def counterexampleF : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, x 2, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

/-- Coordinate 0 of `counterexampleF`. -/
@[simp]
theorem counterexampleF_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleF x 0 = x 0 := by rfl

/-- Coordinate 1 of `counterexampleF`. -/
@[simp]
theorem counterexampleF_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleF x 1 = x 1 := by rfl

/-- Coordinate 2 of `counterexampleF`. -/
@[simp]
theorem counterexampleF_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleF x 2 = x 2 := by rfl

/-- Coordinate 3 of `counterexampleF`. -/
@[simp]
theorem counterexampleF_apply_three (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleF x 3 = 0 := by rfl

/-- The composite function `ψ := g ∘ F` on `ℝ³`. -/
def counterexamplePsi : EuclideanSpace ℝ (Fin 3) → EReal :=
  fun x ↦ counterexampleG (counterexampleF x)

/-- Definitional unfolding of `counterexamplePsi`. -/
theorem counterexamplePsi_def :
    counterexamplePsi = fun x ↦ counterexampleG (counterexampleF x) := by rfl

/-- Pointwise evaluation of `counterexamplePsi`. -/
@[simp]
theorem counterexamplePsi_apply (x : EuclideanSpace ℝ (Fin 3)) :
    counterexamplePsi x = counterexampleG (counterexampleF x) := by rfl

/-- The dual vector `v̄ := (0, 0, -1) ∈ ℝ³`. -/
def counterexampleVBar : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)

/-- Definitional unfolding of `counterexampleVBar`. -/
theorem counterexampleVBar_def :
    counterexampleVBar = EuclideanSpace.single (2 : Fin 3) (-1 : ℝ) := by rfl

/-- The multiplier `ȳ := (0, 0, -1, 0) ∈ ℝ⁴`. -/
def counterexampleYBar : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (2 : Fin 4) (-1 : ℝ)

/-- Definitional unfolding of `counterexampleYBar`. -/
theorem counterexampleYBar_def :
    counterexampleYBar = EuclideanSpace.single (2 : Fin 4) (-1 : ℝ) := by rfl

/-! ### 2. Private Euclidean and Elementary Helpers -/

section Helpers

private abbrev H3 := EuclideanSpace ℝ (Fin 3)
private abbrev H4 := EuclideanSpace ℝ (Fin 4)

private def mk3 (a b c : ℝ) : H3 := WithLp.toLp 2 ![a, b, c]
private def mk4 (a b c d : ℝ) : H4 := WithLp.toLp 2 ![a, b, c, d]

private lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
private lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
private lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl
private lemma mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
private lemma mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
private lemma mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
private lemma mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

private lemma fin3_norm_sq (x : H3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin4_norm_sq (x : H4) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin3_norm_eq_sqrt (x : H3) :
    ‖x‖ = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
  rw [← fin3_norm_sq x, Real.sqrt_sq (norm_nonneg x)]

private lemma fin4_norm_eq_sqrt (x : H4) :
    ‖x‖ = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by
  rw [← fin4_norm_sq x, Real.sqrt_sq (norm_nonneg x)]

private lemma fin4_inner (x y : H4) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [RCLike.inner_apply, mul_comm]

private lemma inner_vBar (x : H3) : ⟪counterexampleVBar, x⟫_ℝ = -x 2 := by
  rw [counterexampleVBar_def, EuclideanSpace.inner_single_left]; simp

private lemma inner_yBar (y : H4) : ⟪counterexampleYBar, y⟫_ℝ = -y 2 := by
  rw [counterexampleYBar_def, EuclideanSpace.inner_single_left]; simp

private lemma adjoint_F_apply (y : H4) (i : Fin 3) :
    counterexampleF.adjoint y i = y i.castSucc := by
  have h := ContinuousLinearMap.adjoint_inner_left counterexampleF (EuclideanSpace.single i 1) y
  rw [EuclideanSpace.inner_single_right] at h
  fin_cases i <;> simpa [fin4_inner] using h

private lemma abs_coord_le_norm4 (x : H4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma abs_coord_le_norm3 (x : H3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma abs_infDist_sub_le (y₁ y₂ : H4) :
    |Metric.infDist y₁ counterexampleC - Metric.infDist y₂ counterexampleC| ≤ ‖y₁ - y₂‖ := by
  rw [abs_sub_le_iff, ← dist_eq_norm]
  have h12 := Metric.infDist_le_infDist_add_dist (x := y₁) (y := y₂) (s := counterexampleC)
  have h21 := Metric.infDist_le_infDist_add_dist (x := y₂) (y := y₁) (s := counterexampleC)
  exact ⟨by linarith, by linarith [dist_comm y₁ y₂]⟩

private lemma max_zero_neg_le_sub {a c : ℝ} (hc : 0 ≤ c) : max 0 (-a) ≤ |a - c| :=
  max_le (abs_nonneg _) (by linarith [abs_sub_comm a c ▸ le_abs_self (c - a)])

private lemma sub_max_zero_eq (a : ℝ) : a - max 0 a = -max 0 (-a) := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha, max_eq_left (by linarith)]; ring
  · rw [max_eq_left ha, max_eq_right (by linarith)]; ring

private lemma max_zero_mul_neg {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    max 0 (-(r * a)) = r * max 0 (-a) := by
  rw [show -(r * a) = r * (-a) by ring, ← mul_zero r, ← mul_max_of_nonneg 0 (-a) hr, mul_zero]

private lemma sqrt_add_le_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b) ≤ a + b / (2 * a) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (a + b / (2 * a)) ^ 2 = a ^ 2 + b + (b / (2 * a)) ^ 2 := by
    field_simp [ha.ne']; ring
  nlinarith [sq_nonneg (b / (2 * a))]

private lemma sq_lin_quad_le {t a b : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (t * a + ((1 / 2) * t ^ 2) * b) ^ 2 ≤ t ^ 2 * (|a| + |b|) ^ 2 := by
  have habs : |t * a + ((1 / 2) * t ^ 2) * b| ≤ t * (|a| + |b|) := by
    calc |t * a + ((1 / 2) * t ^ 2) * b|
        ≤ |t * a| + |((1 / 2) * t ^ 2) * b| := abs_add_le _ _
      _ = t * |a| + ((1 / 2) * t ^ 2) * |b| := by
          rw [abs_mul, abs_mul, abs_of_pos ht0,
            abs_of_pos (show (0 : ℝ) < (1 / 2) * t ^ 2 by positivity)]
      _ ≤ t * (|a| + |b|) := by
          have ht2 : (1 / 2) * t ^ 2 ≤ t := by nlinarith
          nlinarith [abs_nonneg b]
  nlinarith [sq_abs (t * a + ((1 / 2) * t ^ 2) * b), abs_nonneg (t * a + ((1 / 2) * t ^ 2) * b)]

end Helpers

/-! ### 3. Properties of `counterexampleC`, `counterexampleG`, and Composite Setup -/

/-- The origin belongs to `counterexampleC`. -/
theorem zero_mem_counterexampleC : (0 : EuclideanSpace ℝ (Fin 4)) ∈ counterexampleC := by
  simp [mem_counterexampleC_iff]

/-- The set `counterexampleC` is closed. -/
theorem counterexampleC_isClosed : IsClosed counterexampleC := by
  have hc : ∀ i : Fin 4, Continuous fun x : H4 ↦ x i := fun i ↦ PiLp.continuous_apply 2 _ i
  rw [counterexampleC_def]
  exact (isClosed_le continuous_const (hc 1)).inter
    ((isClosed_le continuous_const (hc 2)).inter
      ((isClosed_le continuous_const (hc 3)).inter
        (isClosed_le ((hc 0).pow 2) ((Real.continuous_sqrt.comp ((hc 1).mul (hc 2))).add (hc 3)))))

/-- The set `counterexampleC` is convex. -/
theorem counterexampleC_convex : Convex ℝ counterexampleC := by
  intro x hx y hy a b ha hb hab
  rcases mem_counterexampleC_iff.mp hx with ⟨hx1, hx2, hx3, hx0⟩
  rcases mem_counterexampleC_iff.mp hy with ⟨hy1, hy2, hy3, hy0⟩
  rw [mem_counterexampleC_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
    have : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have hcs : a * Real.sqrt (x 1 * x 2) + b * Real.sqrt (y 1 * y 2) ≤
      Real.sqrt ((a * x 1 + b * y 1) * (a * x 2 + b * y 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hprod : Real.sqrt (x 1 * x 2) * Real.sqrt (y 1 * y 2) =
        Real.sqrt (x 1 * y 2) * Real.sqrt (y 1 * x 2) := by
      rw [← Real.sqrt_mul (mul_nonneg hx1 hx2), ← Real.sqrt_mul (mul_nonneg hx1 hy2)]
      congr 1; ring
    have hamgm : 2 * (Real.sqrt (x 1 * y 2) * Real.sqrt (y 1 * x 2)) ≤ x 1 * y 2 + y 1 * x 2 := by
      nlinarith [sq_nonneg (Real.sqrt (x 1 * y 2) - Real.sqrt (y 1 * x 2)),
        Real.sq_sqrt (mul_nonneg hx1 hy2), Real.sq_sqrt (mul_nonneg hy1 hx2)]
    have hexp : (a * Real.sqrt (x 1 * x 2) + b * Real.sqrt (y 1 * y 2)) ^ 2 =
        a ^ 2 * (x 1 * x 2) + b ^ 2 * (y 1 * y 2) +
          a * b * (2 * (Real.sqrt (x 1 * y 2) * Real.sqrt (y 1 * x 2))) := by
      rw [← hprod]
      nlinarith [Real.sq_sqrt (mul_nonneg hx1 hx2), Real.sq_sqrt (mul_nonneg hy1 hy2)]
    nlinarith [mul_nonneg ha hb]
  nlinarith [mul_le_mul_of_nonneg_left hx0 ha, mul_le_mul_of_nonneg_left hy0 hb]

private lemma infDist_counterexampleC_convexOn :
    ConvexOn ℝ Set.univ (fun y : H4 ↦ Metric.infDist y counterexampleC) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hne : counterexampleC.Nonempty := ⟨0, zero_mem_counterexampleC⟩
  by_contra hlt; push Not at hlt
  set δ := Metric.infDist (a • y₁ + b • y₂) counterexampleC -
      (a * Metric.infDist y₁ counterexampleC + b * Metric.infDist y₂ counterexampleC)
  obtain ⟨c₁, hc₁, hd₁⟩ := (Metric.infDist_lt_iff hne).mp
    (show Metric.infDist y₁ counterexampleC < Metric.infDist y₁ counterexampleC + δ / 2 by linarith)
  obtain ⟨c₂, hc₂, hd₂⟩ := (Metric.infDist_lt_iff hne).mp
    (show Metric.infDist y₂ counterexampleC < Metric.infDist y₂ counterexampleC + δ / 2 by linarith)
  have hle := Metric.infDist_le_dist_of_mem (x := a • y₁ + b • y₂)
    (counterexampleC_convex hc₁ hc₂ ha hb hab)
  have hdist : dist (a • y₁ + b • y₂) (a • c₁ + b • c₂) ≤ a * dist y₁ c₁ + b * dist y₂ c₂ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show a • y₁ + b • y₂ - (a • c₁ + b • c₂) = a • (y₁ - c₁) + b • (y₂ - c₂) by
        rw [smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  nlinarith [mul_le_mul_of_nonneg_left hd₁.le ha, mul_le_mul_of_nonneg_left hd₂.le hb]

private lemma counterexampleG_convex_epigraph : Convex ℝ (epigraph counterexampleG) := by
  rw [epigraph_def]
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, counterexampleG_apply, EReal.coe_le_coe_iff,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hc := infDist_counterexampleC_convexOn.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

private lemma counterexampleG_isClosedConvexProper :
    NonsmoothOptimization.IsClosedConvexProper counterexampleG := by
  rw [NonsmoothOptimization.isClosedConvexProper_iff]
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp (Metric.continuous_infDist_pt _)).lowerSemicontinuous,
    by simpa [epigraph_def] using counterexampleG_convex_epigraph⟩

private lemma counterexampleG_zero : counterexampleG 0 = 0 := by
  rw [counterexampleG_apply, Metric.infDist_zero_of_mem zero_mem_counterexampleC, EReal.coe_zero]

private lemma counterexamplePsi_zero : counterexamplePsi 0 = 0 := by
  rw [counterexamplePsi_apply, map_zero, counterexampleG_zero]

private lemma counterexampleF_isExtendedTwiceDiffAtVec :
    IsExtendedTwiceDiffAtVec counterexampleF 0 counterexampleF 0 := by
  have h1 := IsExtendedTwiceDiffAtVec.of_contDiffAt_two
    ((counterexampleF.contDiff (n := (2 : ℕ∞))).contDiffAt (x := (0 : H3)))
  have hfd1 : fderiv ℝ counterexampleF 0 = counterexampleF := ContinuousLinearMap.fderiv _
  have hfd2 : fderiv ℝ (fderiv ℝ counterexampleF) 0 = 0 := by
    have heq : fderiv ℝ counterexampleF = Function.const H3 counterexampleF := by
      ext x v; simp [ContinuousLinearMap.fderiv]
    rw [heq]; simp
  rwa [hfd1, hfd2] at h1

/-- The triple `(counterexamplePsi, counterexampleG, counterexampleF)` satisfies `IsCompositeRep`
at `0` with derivative `counterexampleF`, zero second derivative, and Lipschitz constant `1`. -/
theorem counterexample_isCompositeRep :
    IsCompositeRep counterexamplePsi counterexampleG counterexampleF 0 counterexampleF 0 1 := by
  rw [isCompositeRep_iff]
  refine ⟨by rw [counterexamplePsi_zero]; exact EReal.coe_ne_bot 0,
    by rw [counterexamplePsi_zero]; exact EReal.coe_ne_top 0,
    ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ rfl⟩,
    counterexampleF_isExtendedTwiceDiffAtVec,
    fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp (Metric.continuous_infDist_pt _)).lowerSemicontinuous,
    counterexampleG_convex_epigraph, ?_⟩
  rw [isRelativelyLipschitzAt_iff]
  refine ⟨zero_le_one, Set.univ, Filter.univ_mem, fun y₁ _ y₂ _ ↦ ?_⟩
  simpa [counterexampleG_apply] using abs_infDist_sub_le y₁ y₂

/-- The composite function `counterexamplePsi` satisfies MSQC at `0` with constant `0`. -/
theorem counterexample_satisfiesMSQCWith :
    SatisfiesMSQCWith counterexamplePsi counterexampleG counterexampleF 0 0 := by
  rw [satisfiesMSQCWith_iff]
  refine ⟨le_rfl, by rw [counterexamplePsi_zero]; exact EReal.coe_ne_bot 0,
    by rw [counterexamplePsi_zero]; exact EReal.coe_ne_top 0,
    Set.univ, Filter.univ_mem, fun x _ ↦ ?_⟩
  have hdom : {z : H3 | counterexamplePsi z ≠ ⊤} = Set.univ := by
    ext z; simp [counterexamplePsi_apply]
  rw [hdom, Metric.infDist_zero_of_mem (Set.mem_univ x), zero_mul]

/-! ### 4. Subdifferentials and Uniqueness of the Lagrange Multiplier -/

private lemma neg_coord2_le_infDist (y : H4) : -y 2 ≤ Metric.infDist y counterexampleC := by
  refine (Metric.le_infDist ⟨0, zero_mem_counterexampleC⟩).mpr fun c hc ↦ ?_
  have hc2 : 0 ≤ c 2 := (mem_counterexampleC_iff.mp hc).2.1
  rw [dist_eq_norm]
  exact (le_trans (by linarith) (abs_sub_comm (y 2) (c 2) ▸ le_abs_self (c 2 - y 2))).trans
    (abs_coord_le_norm4 (y - c) 2)

private lemma yBar_mem_proximalSubdiff_g :
    counterexampleYBar ∈ VariationalAnalysis.proximalSubdiff counterexampleG 0 := by
  refine VariationalAnalysis.convex_subdiff_subset_proximalSubdiff counterexampleG 0 ?_
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [counterexampleG_zero]; exact EReal.coe_ne_bot 0,
    by rw [counterexampleG_zero]; exact EReal.coe_ne_top 0, fun y ↦ ?_⟩
  rw [counterexampleG_zero, zero_add, sub_zero, counterexampleG_apply]
  change (⟪y, counterexampleYBar⟫_ℝ : EReal) ≤ (Metric.infDist y counterexampleC : EReal)
  rw [real_inner_comm, inner_yBar, EReal.coe_le_coe_iff]
  exact neg_coord2_le_infDist y

private lemma vBar_mem_proximalSubdiff_psi :
    counterexampleVBar ∈ VariationalAnalysis.proximalSubdiff counterexamplePsi 0 := by
  refine VariationalAnalysis.convex_subdiff_subset_proximalSubdiff counterexamplePsi 0 ?_
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [counterexamplePsi_zero]; exact EReal.coe_ne_bot 0,
    by rw [counterexamplePsi_zero]; exact EReal.coe_ne_top 0, fun x ↦ ?_⟩
  rw [counterexamplePsi_zero, zero_add, sub_zero, counterexamplePsi_apply, counterexampleG_apply]
  change (⟪x, counterexampleVBar⟫_ℝ : EReal) ≤
    (Metric.infDist (counterexampleF x) counterexampleC : EReal)
  rw [real_inner_comm, inner_vBar, EReal.coe_le_coe_iff]
  simpa [counterexampleF_apply_two] using neg_coord2_le_infDist (counterexampleF x)

/-- The vector `counterexampleVBar` belongs to the limiting subdifferential of `counterexamplePsi`
at `0`. -/
theorem counterexampleVBar_mem_innerLimitingSubdiff :
    counterexampleVBar ∈ VariationalAnalysis.innerLimitingSubdiff counterexamplePsi 0 :=
  VariationalAnalysis.proximalSubdiff_subset_innerLimitingSubdiff counterexamplePsi 0
    vBar_mem_proximalSubdiff_psi

/-- Any Lagrange multiplier `y ∈ ∂g(0)` satisfying `F* y = v̄` equals `counterexampleYBar`. -/
theorem counterexample_multiplier_unique {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ VariationalAnalysis.innerLimitingSubdiff counterexampleG 0)
    (hadj : counterexampleF.adjoint y = counterexampleVBar) :
    y = counterexampleYBar := by
  rw [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
    counterexampleG_isClosedConvexProper 0, TauCeti.mem_subdifferential_iff] at hy
  have h1 := hy.2.2 y
  rw [counterexampleG_zero, zero_add, sub_zero, counterexampleG_apply] at h1
  change (⟪y, y⟫_ℝ : EReal) ≤ (Metric.infDist y counterexampleC : EReal) at h1
  rw [real_inner_self_eq_norm_sq, EReal.coe_le_coe_iff] at h1
  have hdist : Metric.infDist y counterexampleC ≤ ‖y‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y) zero_mem_counterexampleC
  have hnorm_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [h1.trans hdist, norm_nonneg y]
  have hy0 : y 0 = 0 := by
    simpa [adjoint_F_apply, counterexampleVBar_def] using congrArg (fun v : H3 ↦ v 0) hadj
  have hy1 : y 1 = 0 := by
    simpa [adjoint_F_apply, counterexampleVBar_def] using congrArg (fun v : H3 ↦ v 1) hadj
  have hy2 : y 2 = -1 := by
    simpa [adjoint_F_apply, counterexampleVBar_def] using congrArg (fun v : H3 ↦ v 2) hadj
  have hy3 : y 3 = 0 := by
    rw [fin4_norm_sq, hy0, hy1, hy2] at hnorm_sq; nlinarith [sq_nonneg (y 3)]
  ext i; fin_cases i <;> simp [hy0, hy1, hy2, hy3, counterexampleYBar_def]

/-! ### 5. Subderivative and Critical Cone of `counterexampleG` -/

private def octantNorm (u : H4) : ℝ :=
  Real.sqrt (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 + max 0 (-u 3) ^ 2)

private lemma octantNorm_continuous : Continuous octantNorm := by
  have hc : ∀ i : Fin 4, Continuous fun u : H4 ↦ u i := fun i ↦ PiLp.continuous_apply 2 _ i
  exact Real.continuous_sqrt.comp
    ((((continuous_const.max (hc 1).neg).pow 2).add ((continuous_const.max (hc 2).neg).pow 2)).add
      ((continuous_const.max (hc 3).neg).pow 2))

private lemma octantNorm_le_infDist (y : H4) :
    octantNorm y ≤ Metric.infDist y counterexampleC := by
  refine (Metric.le_infDist ⟨0, zero_mem_counterexampleC⟩).mpr fun c hc ↦ ?_
  rcases mem_counterexampleC_iff.mp hc with ⟨hc1, hc2, hc3, _⟩
  rw [dist_eq_norm, fin4_norm_eq_sqrt, octantNorm]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ∀ (a : ℝ) {b : ℝ}, 0 ≤ b → max 0 (-a) ^ 2 ≤ (a - b) ^ 2 := fun a {b} hb ↦ by
    have := max_zero_neg_le_sub (a := a) hb
    nlinarith [le_max_left (0 : ℝ) (-a), sq_abs (a - b)]
  simp only [PiLp.sub_apply]
  nlinarith [sq_nonneg (y 0 - c 0), hsq (y 1) hc1, hsq (y 2) hc2, hsq (y 3) hc3]

private lemma octantNorm_smul {t : ℝ} (ht : 0 ≤ t) (u : H4) :
    octantNorm (t • u) = t * octantNorm u := by
  simp only [octantNorm, PiLp.smul_apply, smul_eq_mul, max_zero_mul_neg ht]
  rw [show (t * max 0 (-u 1)) ^ 2 + (t * max 0 (-u 2)) ^ 2 + (t * max 0 (-u 3)) ^ 2 =
      t ^ 2 * (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 + max 0 (-u 3) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private lemma subderiv_counterexampleG (u : H4) :
    VariationalAnalysis.subderiv counterexampleG 0 u = (octantNorm u : EReal) := by
  refine le_antisymm ?_ ?_
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
        (Filter.Eventually.of_forall ht_pos)
    have hcomp : VariationalAnalysis.subderiv counterexampleG 0 u ≤
        Filter.liminf (fun k ↦ ((t k)⁻¹ : ℝ) *
          (counterexampleG (0 + t k • u) + (-(counterexampleG 0).toReal : ℝ))) atTop := by
      rw [VariationalAnalysis.subderiv_def, Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun _ ha ↦ (ht_nhds.prodMk tendsto_const_nhds).eventually ha
    have hub : ∀ k, ((t k)⁻¹ : ℝ) * Metric.infDist (t k • u) counterexampleC ≤
        Real.sqrt (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 +
          (max 0 (-u 3) + t k * (u 0) ^ 2) ^ 2) := fun k ↦ by
      have htk := ht_pos k
      let c : H4 := mk4 (t k * u 0) (t k * max 0 (u 1)) (t k * max 0 (u 2))
        (t k * max 0 (u 3) + (t k) ^ 2 * (u 0) ^ 2)
      have hc_mem : c ∈ counterexampleC := by
        rw [mem_counterexampleC_iff]
        refine ⟨mul_nonneg htk.le (le_max_left _ _), mul_nonneg htk.le (le_max_left _ _),
          add_nonneg (mul_nonneg htk.le (le_max_left _ _)) (by positivity), ?_⟩
        simp only [c, mk4_0, mk4_1, mk4_2, mk4_3]
        nlinarith [Real.sqrt_nonneg (t k * max 0 (u 1) * (t k * max 0 (u 2))),
          mul_nonneg htk.le (le_max_left (0 : ℝ) (u 3))]
      have hdist : Metric.infDist (t k • u) counterexampleC ≤ ‖t k • u - c‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
      have hnorm : ‖t k • u - c‖ = t k * Real.sqrt (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 +
          (max 0 (-u 3) + t k * (u 0) ^ 2) ^ 2) := by
        rw [fin4_norm_eq_sqrt]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, mk4_0, mk4_1, mk4_2, mk4_3]
        have h1 : t k * u 1 - t k * max 0 (u 1) = -(t k * max 0 (-u 1)) := by
          rw [← mul_sub, sub_max_zero_eq]; ring
        have h2 : t k * u 2 - t k * max 0 (u 2) = -(t k * max 0 (-u 2)) := by
          rw [← mul_sub, sub_max_zero_eq]; ring
        have h3 : t k * u 3 - (t k * max 0 (u 3) + (t k) ^ 2 * (u 0) ^ 2) =
            -(t k * (max 0 (-u 3) + t k * (u 0) ^ 2)) := by
          have := sub_max_zero_eq (u 3); nlinarith
        rw [sub_self, zero_pow two_ne_zero, zero_add, h1, h2, h3,
          show (-(t k * max 0 (-u 1))) ^ 2 + (-(t k * max 0 (-u 2))) ^ 2 +
              (-(t k * (max 0 (-u 3) + t k * (u 0) ^ 2))) ^ 2 =
              (t k) ^ 2 * (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 +
                (max 0 (-u 3) + t k * (u 0) ^ 2) ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htk.le]
      calc (t k)⁻¹ * Metric.infDist (t k • u) counterexampleC
          ≤ (t k)⁻¹ * ‖t k • u - c‖ := mul_le_mul_of_nonneg_left hdist (inv_pos.mpr htk).le
        _ = _ := by rw [hnorm, inv_mul_cancel_left₀ htk.ne']
    have htend_rhs : Tendsto (fun k ↦ ((Real.sqrt (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 +
        (max 0 (-u 3) + t k * (u 0) ^ 2) ^ 2) : ℝ) : EReal)) atTop (𝓝 (octantNorm u : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp ?_)
      simpa using ((tendsto_const_nhds.add (ht_zero.mul_const ((u 0) ^ 2))).pow 2).const_add
        (max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2)
    refine hcomp.trans ?_
    rw [← htend_rhs.liminf_eq]
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    rw [zero_add, counterexampleG_zero, counterexampleG_apply, EReal.toReal_zero, neg_zero,
      EReal.coe_zero, add_zero, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact hub k
  · rw [VariationalAnalysis.subderiv_def]
    have htend : Tendsto (fun p : ℝ × H4 ↦ (octantNorm p.2 : EReal))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 (octantNorm u : EReal)) :=
      ((continuous_coe_real_ereal.comp octantNorm_continuous).tendsto u).comp tendsto_snd
    rw [← htend.liminf_eq]
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
    have ht0 : (0 : ℝ) < p.1 := ht
    rw [zero_add, counterexampleG_zero, counterexampleG_apply, EReal.toReal_zero, neg_zero,
      EReal.coe_zero, add_zero, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h1 := octantNorm_le_infDist (p.1 • p.2)
    rw [octantNorm_smul ht0.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht0).le
    rwa [inv_mul_cancel_left₀ ht0.ne'] at h2

private lemma mem_criticalCone_counterexampleG_iff (u : H4) :
    u ∈ VariationalAnalysis.criticalCone counterexampleG 0 counterexampleYBar ↔
      0 ≤ u 1 ∧ u 2 ≤ 0 ∧ 0 ≤ u 3 := by
  rw [VariationalAnalysis.mem_criticalCone_iff, subderiv_counterexampleG, inner_yBar,
    EReal.coe_eq_coe_iff]
  constructor
  · intro h
    have hnn : 0 ≤ octantNorm u := Real.sqrt_nonneg _
    have hu2 : u 2 ≤ 0 := by linarith
    have hsq : max 0 (-u 1) ^ 2 + max 0 (-u 2) ^ 2 + max 0 (-u 3) ^ 2 = (-u 2) ^ 2 := by
      have h' := congrArg (fun r : ℝ ↦ r ^ 2) h
      dsimp only [octantNorm] at h'
      rwa [Real.sq_sqrt (by positivity)] at h'
    rw [max_eq_right (show (0 : ℝ) ≤ -u 2 by linarith)] at hsq
    have h1 : max 0 (-u 1) = 0 := by
      nlinarith [sq_nonneg (max 0 (-u 1)), sq_nonneg (max 0 (-u 3)), le_max_left (0 : ℝ) (-u 1)]
    have h3 : max 0 (-u 3) = 0 := by
      nlinarith [sq_nonneg (max 0 (-u 1)), sq_nonneg (max 0 (-u 3)), le_max_left (0 : ℝ) (-u 3)]
    exact ⟨by linarith [le_max_right (0 : ℝ) (-u 1)], hu2,
      by linarith [le_max_right (0 : ℝ) (-u 3)]⟩
  · rintro ⟨hu1, hu2, hu3⟩
    simp only [octantNorm, max_eq_left (show -u 1 ≤ 0 by linarith),
      max_eq_right (show (0 : ℝ) ≤ -u 2 by linarith), max_eq_left (show -u 3 ≤ 0 by linarith),
      zero_pow two_ne_zero, zero_add, add_zero, Real.sqrt_sq (show (0 : ℝ) ≤ -u 2 by linarith)]

/-! ### 6. Strong Parabolic Regularity of `counterexampleG` at `(0, ȳ)` -/

/-- The outer function `counterexampleG` is strongly parabolically regular at `(0, ȳ)`. -/
theorem counterexampleG_isParabolicallyRegular :
    VariationalAnalysis.IsParabolicallyRegularAtFor counterexampleG 0 counterexampleYBar := by
  rw [VariationalAnalysis.isParabolicallyRegularAtFor_iff_exists_parabolicSubderiv
    yBar_mem_proximalSubdiff_g]
  intro u hu _
  rcases (mem_criticalCone_counterexampleG_iff u).mp hu with ⟨hu1, hu2, hu3⟩
  have hsd_u : VariationalAnalysis.subderiv counterexampleG 0 u = ((-u 2 : ℝ) : EReal) := by
    rw [VariationalAnalysis.mem_criticalCone_iff.mp hu, inner_yBar]
  have hsec_ge : (0 : EReal) ≤
      VariationalAnalysis.secondSubderiv counterexampleG 0 counterexampleYBar u := by
    rw [VariationalAnalysis.secondSubderiv_eq_liminf_secondDiffQuotient
      (by simp) (by simp)]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
    have ht0 : (0 : ℝ) < p.1 := ht
    rw [VariationalAnalysis.secondDiffQuotient_apply, zero_add, counterexampleG_zero,
      counterexampleG_apply, EReal.toReal_zero, inner_yBar, neg_zero, zero_sub, ← EReal.coe_add,
      ← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonneg (by positivity) ?_
    have := neg_coord2_le_infDist (p.1 • p.2)
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    linarith
  let q : H4 := EuclideanSpace.single (3 : Fin 4) (2 * (u 0) ^ 2)
  have hqy : ⟪q, counterexampleYBar⟫_ℝ = 0 := by rw [real_inner_comm, inner_yBar]; simp [q]
  have hpdq_zero : ∀ t > (0 : ℝ),
      VariationalAnalysis.parabolicDiffQuotient counterexampleG 0 u t q = 0 := fun t ht ↦ by
    rw [VariationalAnalysis.parabolicDiffQuotient_apply, zero_add, counterexampleG_zero,
      counterexampleG_apply, EReal.toReal_zero, hsd_u, EReal.toReal_coe]
    let y : H4 := t • u + ((1 / 2) * t ^ 2) • q
    let c : H4 := mk4 (t * u 0) (t * u 1) 0 (t * u 3 + t ^ 2 * (u 0) ^ 2)
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3, mul_zero, Real.sqrt_zero, zero_add]
      refine ⟨mul_nonneg ht.le hu1, le_rfl,
        add_nonneg (mul_nonneg ht.le hu3) (by positivity), ?_⟩
      nlinarith [mul_nonneg ht.le hu3]
    have hinf_le : Metric.infDist y counterexampleC ≤ -t * u 2 := by
      have h1 : Metric.infDist y counterexampleC ≤ ‖y - c‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
      refine h1.trans_eq ?_
      rw [fin4_norm_eq_sqrt]
      have hd0 : (y - c) 0 = 0 := by simp [y, c, q, mk4_0]
      have hd1 : (y - c) 1 = 0 := by simp [y, c, q, mk4_1]
      have hd2 : (y - c) 2 = t * u 2 := by simp [y, c, q, mk4_2]
      have hd3 : (y - c) 3 = 0 := by simp [y, c, q, mk4_3]; ring
      rw [hd0, hd1, hd2, hd3, zero_pow two_ne_zero, zero_add, zero_add, add_zero,
        show (t * u 2) ^ 2 = (-t * u 2) ^ 2 by ring, Real.sqrt_sq (by nlinarith : 0 ≤ -t * u 2)]
    have hinf_ge : -t * u 2 ≤ Metric.infDist y counterexampleC := by
      have := neg_coord2_le_infDist y
      have hy2 : y 2 = t * u 2 := by simp [y, q]
      linarith
    have hinf_eq : Metric.infDist y counterexampleC = -t * u 2 := le_antisymm hinf_le hinf_ge
    change ((2 / t ^ 2 : ℝ) : EReal) * ((Metric.infDist y counterexampleC : EReal) +
      ((-(0 : ℝ) - t * (-u 2) : ℝ) : EReal)) = 0
    rw [hinf_eq, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_zero]; congr 1; ring
  have hps_le : VariationalAnalysis.parabolicSubderiv counterexampleG 0 u q ≤ 0 := by
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hseq := VariationalAnalysis.parabolicSubderiv_le_liminf_seq
      (f := counterexampleG) (xBar := 0) (w := u) (z := q) (t := t) (zSeq := fun _ ↦ q)
      (fun k ↦ by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) tendsto_const_nhds
    have heq : (fun k ↦ VariationalAnalysis.parabolicDiffQuotient counterexampleG 0 u (t k) q) =
        fun _ ↦ (0 : EReal) := funext fun k ↦ hpdq_zero (t k) (by positivity)
    rwa [heq, Filter.liminf_const] at hseq
  have hle_ps := VariationalAnalysis.secondSubderiv_le_parabolicSubderiv_sub_inner
    (by simp) (by simp) hu q
  rw [hqy, neg_zero, EReal.coe_zero, add_zero] at hle_ps
  have hsec_eq : VariationalAnalysis.secondSubderiv counterexampleG 0 counterexampleYBar u = 0 :=
    le_antisymm (hle_ps.trans hps_le) hsec_ge
  have hps_eq : VariationalAnalysis.parabolicSubderiv counterexampleG 0 u q = 0 :=
    le_antisymm hps_le (hsec_ge.trans hle_ps)
  exact ⟨q, by rw [hps_eq]; exact EReal.coe_ne_top 0, by rw [hsec_eq, hps_eq, hqy]; simp⟩

/-! ### 7. Parabolic Epi-Differentiability of `counterexampleG` on `K_g(0, ȳ)` -/

private def parabolicQuotG (u : H4) (t : ℝ) (q : H4) : ℝ :=
  (2 / t ^ 2) * (Metric.infDist (t • u + ((1 / 2) * t ^ 2) • q) counterexampleC + t * u 2)

private lemma parabolicDiffQuotient_counterexampleG {u : H4}
    (hu : u ∈ VariationalAnalysis.criticalCone counterexampleG 0 counterexampleYBar)
    (t : ℝ) (q : H4) :
    VariationalAnalysis.parabolicDiffQuotient counterexampleG 0 u t q =
      (parabolicQuotG u t q : EReal) := by
  have hsd : VariationalAnalysis.subderiv counterexampleG 0 u = ((-u 2 : ℝ) : EReal) := by
    rw [VariationalAnalysis.mem_criticalCone_iff.mp hu, inner_yBar]
  rw [VariationalAnalysis.parabolicDiffQuotient_apply, zero_add, counterexampleG_zero,
    counterexampleG_apply, EReal.toReal_zero, hsd, EReal.toReal_coe, ← EReal.coe_add,
    ← EReal.coe_mul]
  congr 1; simp only [parabolicQuotG]; ring

private lemma parabolicQuotG_lip (u : H4) {t : ℝ} (ht : 0 < t) (q q' : H4) :
    |parabolicQuotG u t q' - parabolicQuotG u t q| ≤ ‖q' - q‖ := by
  have h1 : parabolicQuotG u t q' - parabolicQuotG u t q =
      (2 / t ^ 2) * (Metric.infDist (t • u + ((1 / 2) * t ^ 2) • q') counterexampleC -
        Metric.infDist (t • u + ((1 / 2) * t ^ 2) • q) counterexampleC) := by
    simp only [parabolicQuotG]; ring
  rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / t ^ 2 by positivity)]
  have hlip := abs_infDist_sub_le (t • u + ((1 / 2) * t ^ 2) • q')
    (t • u + ((1 / 2) * t ^ 2) • q)
  rw [show t • u + ((1 / 2) * t ^ 2) • q' - (t • u + ((1 / 2) * t ^ 2) • q) =
      ((1 / 2) * t ^ 2) • (q' - q) by rw [smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hlip
  exact (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by field_simp [ht.ne'])

private lemma isParabolicallyEpiDiff_of_forall_tendsto {u : H4}
    (hu : u ∈ VariationalAnalysis.criticalCone counterexampleG 0 counterexampleYBar)
    (hlim : ∀ q : H4, ∃ L : ℝ, Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    VariationalAnalysis.IsParabolicallyEpiDiffAtFor counterexampleG 0 u := by
  have hsd : VariationalAnalysis.subderiv counterexampleG 0 u = ((-u 2 : ℝ) : EReal) := by
    rw [VariationalAnalysis.mem_criticalCone_iff.mp hu, inner_yBar]
  have hps_eq : ∀ q : H4, ∀ L : ℝ,
      Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ)) (𝓝 L) →
      VariationalAnalysis.parabolicSubderiv counterexampleG 0 u q = (L : EReal) := fun q L hL ↦ by
    have hprod : Tendsto (fun p : ℝ × H4 ↦ parabolicQuotG u p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 q) (𝓝 L) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |parabolicQuotG u t q - L| < ε / 2 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hL (ε / 2) (by linarith)
      filter_upwards [prod_mem_prod (Filter.inter_mem self_mem_nhdsWithin h1)
        (Metric.ball_mem_nhds q (show (0 : ℝ) < ε / 2 by linarith))] with p ⟨⟨ht, hpt⟩, hpq⟩
      rw [Real.dist_eq]
      have hpt' : |parabolicQuotG u p.1 q - L| < ε / 2 := hpt
      have hlip := parabolicQuotG_lip u ht q p.2
      have hq : ‖p.2 - q‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hpq
      have htri := abs_add_le (parabolicQuotG u p.1 p.2 - parabolicQuotG u p.1 q)
        (parabolicQuotG u p.1 q - L)
      rw [sub_add_sub_cancel] at htri; linarith
    have hprodE : Tendsto (fun p : ℝ × H4 ↦ VariationalAnalysis.parabolicDiffQuotient
        counterexampleG 0 u p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 q) (𝓝 (L : EReal)) := by
      simp_rw [parabolicDiffQuotient_counterexampleG hu]
      exact (continuous_coe_real_ereal.tendsto L).comp hprod
    rw [VariationalAnalysis.parabolicSubderiv_def]
    exact hprodE.liminf_eq
  rw [VariationalAnalysis.isParabolicallyEpiDiffAtFor_iff]
  obtain ⟨L0, hL0⟩ := hlim 0
  refine ⟨by rw [counterexampleG_zero]; exact EReal.coe_ne_bot 0,
    by rw [counterexampleG_zero]; exact EReal.coe_ne_top 0,
    by rw [hsd]; exact EReal.coe_ne_bot _,
    by rw [hsd]; exact EReal.coe_ne_top _,
    ⟨0, by rw [hps_eq 0 L0 hL0]; exact EReal.coe_ne_top _⟩,
    fun q t ht_pos ht_zero ↦ ?_⟩
  obtain ⟨L, hL⟩ := hlim q
  refine ⟨fun _ ↦ q, tendsto_const_nhds, ?_⟩
  rw [hps_eq q L hL]
  have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
      (Filter.Eventually.of_forall ht_pos)
  simp_rw [parabolicDiffQuotient_counterexampleG hu]
  exact ((continuous_coe_real_ereal.tendsto L).comp hL).comp ht_nhds

private lemma parabolicQuotG_tendsto_case1 {u : H4} (hu1 : 0 ≤ u 1) (hu2 : u 2 < 0)
    (hu3 : 0 ≤ u 3) (q : H4) :
    Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ)) (𝓝 (-q 2)) := by
  let M : ℝ := |q 1| + |q 3| + 2 * (|u 0| + |q 0|) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 ((-u 2) / (|q 2| + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have ht_tend : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ ↦ -q 2 + 4 * M ^ 2 / (-u 2) * t) (𝓝[>] (0 : ℝ)) (𝓝 (-q 2)) by
      simpa using (tendsto_const_nhds (x := -q 2)).add (ht_tend.const_mul (4 * M ^ 2 / (-u 2))))
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    have hge := neg_coord2_le_infDist (t • u + ((1 / 2) * t ^ 2) • q)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hge
    simp only [parabolicQuotG]
    have hmul := mul_le_mul_of_nonneg_left (show (1 / 2) * t ^ 2 * (-q 2) ≤
        Metric.infDist (t • u + ((1 / 2) * t ^ 2) • q) counterexampleC + t * u 2 by linarith)
      (show (0 : ℝ) ≤ 2 / t ^ 2 by positivity)
    have hsimp : (2 / t ^ 2) * ((1 / 2) * t ^ 2 * (-q 2)) = -q 2 := by field_simp [ht0.ne']
    linarith
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
    have ht1 : t ≤ 1 := htδ.le.trans (min_le_left _ _)
    have htq : t * |q 2| ≤ -u 2 := by
      have h1 : t * (|q 2| + 1) ≤ -u 2 :=
        (le_div_iff₀ (by positivity)).mp (htδ.le.trans (min_le_right _ _))
      nlinarith [abs_nonneg (q 2)]
    set r : ℝ := (1 / 2) * t ^ 2
    have hr_eq : r = (1 / 2) * t ^ 2 := rfl
    set y : H4 := t • u + r • q
    let c : H4 := mk4 (y 0) (max 0 (y 1)) 0 (max 0 (y 3) + (y 0) ^ 2)
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      refine ⟨le_max_left _ _, le_rfl, add_nonneg (le_max_left _ _) (sq_nonneg _), ?_⟩
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3, mul_zero, Real.sqrt_zero, zero_add]
      linarith [le_max_left (0 : ℝ) (y 3)]
    have hy1 : max 0 (-y 1) ≤ M * t ^ 2 := by
      have hval : y 1 = t * u 1 + (1 / 2) * t ^ 2 * q 1 := by simp [y, r]
      refine max_le (by positivity) ?_
      have h1 : -y 1 ≤ (1 / 2) * t ^ 2 * |q 1| := by
        nlinarith [mul_nonneg ht0.le hu1, neg_le_abs (q 1), sq_nonneg t]
      nlinarith [sq_nonneg t, abs_nonneg (q 1), abs_nonneg (q 3), sq_nonneg (|u 0| + |q 0|)]
    have hy3 : max 0 (-y 3) + (y 0) ^ 2 ≤ M * t ^ 2 := by
      have hval3 : y 3 = t * u 3 + (1 / 2) * t ^ 2 * q 3 := by simp [y, r]
      have hmax3 : max 0 (-y 3) ≤ (1 / 2) * t ^ 2 * |q 3| :=
        max_le (by positivity)
          (by nlinarith [mul_nonneg ht0.le hu3, neg_le_abs (q 3), sq_nonneg t])
      have hsq0 : (y 0) ^ 2 ≤ t ^ 2 * (|u 0| + |q 0|) ^ 2 := by
        have : y 0 = t * u 0 + ((1 / 2) * t ^ 2) * q 0 := by simp [y, r]
        rw [this]; exact sq_lin_quad_le ht0 ht1
      nlinarith [sq_nonneg t, abs_nonneg (q 1), abs_nonneg (q 3), sq_nonneg (|u 0| + |q 0|)]
    set A : ℝ := -y 2
    have hA_ge : (-u 2) / 2 * t ≤ A := by
      have hy2 : y 2 = t * u 2 + (1 / 2) * t ^ 2 * q 2 := by simp [y, r]
      have hq2 : (1 / 2) * t ^ 2 * q 2 ≤ (t / 2) * (-u 2) := by
        have := le_abs_self (q 2)
        nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (1 / 2) * t ^ 2 by positivity)]
      linarith
    have hA_pos : 0 < A := by nlinarith
    have hdist : Metric.infDist y counterexampleC ≤ ‖y - c‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
    have hnorm : ‖y - c‖ ≤ A + (2 * M ^ 2 * t ^ 4) / (2 * A) := by
      rw [fin4_norm_eq_sqrt]
      have hd0 : (y - c) 0 = 0 := by simp [c, mk4_0]
      have hd1 : (y - c) 1 = -max 0 (-y 1) := by simpa [c, mk4_1] using sub_max_zero_eq (y 1)
      have hd2 : (y - c) 2 = -A := by simp [c, mk4_2, A]
      have hd3 : (y - c) 3 = -(max 0 (-y 3) + (y 0) ^ 2) := by
        have := sub_max_zero_eq (y 3); simp only [PiLp.sub_apply, c, mk4_3]; linarith
      rw [hd0, hd1, hd2, hd3]
      have hsum : (0 : ℝ) ^ 2 + (-max 0 (-y 1)) ^ 2 + (-A) ^ 2 +
          (-(max 0 (-y 3) + (y 0) ^ 2)) ^ 2 ≤ A ^ 2 + 2 * M ^ 2 * t ^ 4 := by
        nlinarith [le_max_left (0 : ℝ) (-y 1), le_max_left (0 : ℝ) (-y 3), sq_nonneg (y 0)]
      exact (Real.sqrt_le_sqrt hsum).trans (sqrt_add_le_add_div hA_pos (by positivity))
    have hA_err : (2 * M ^ 2 * t ^ 4) / (2 * A) ≤ (2 * M ^ 2 / (-u 2)) * t ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left (show 2 * ((-u 2) / 2 * t) ≤ 2 * A by linarith)
        (show (0 : ℝ) ≤ (2 * M ^ 2 / (-u 2)) * t ^ 3 by
          have : 0 < -u 2 := by linarith
          positivity)
      have hsimp : (2 * M ^ 2 / (-u 2)) * t ^ 3 * (2 * ((-u 2) / 2 * t)) = 2 * M ^ 2 * t ^ 4 := by
        have hne : u 2 ≠ 0 := hu2.ne
        field_simp [hne]
      linarith
    have hinf_le : Metric.infDist y counterexampleC + t * u 2 ≤
        r * (-q 2) + (2 * M ^ 2 / (-u 2)) * t ^ 3 := by
      have : A + t * u 2 = r * (-q 2) := by
        simp only [A, y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      linarith
    simp only [parabolicQuotG]
    refine (mul_le_mul_of_nonneg_left hinf_le (by positivity)).trans_eq ?_
    have hne : u 2 ≠ 0 := hu2.ne
    rw [hr_eq]; field_simp [ht0.ne', hne]; ring

private lemma parabolicQuotG_tendsto_case2 {u : H4} (hu1 : 0 ≤ u 1) (hu2 : u 2 = 0)
    (hu3 : 0 < u 3) (q : H4) :
    ∃ L : ℝ, Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hev_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      parabolicQuotG u t q =
        (2 / t ^ 2) * Real.sqrt (max 0 (-(t * u 1 + ((1 / 2) * t ^ 2) * q 1)) ^ 2 +
          max 0 (-(((1 / 2) * t ^ 2) * q 2)) ^ 2) := by
    let B : ℝ := |q 3| + 2 * (|u 0| + |q 0|) ^ 2 + 1
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := min 1 (u 3 / B)
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hu3 hB_pos))] with t ⟨ht0, htδ⟩
    have ht1 : t ≤ 1 := htδ.le.trans (min_le_left _ _)
    have htB : t * B ≤ u 3 := (le_div_iff₀ hB_pos).mp (htδ.le.trans (min_le_right _ _))
    set y : H4 := t • u + ((1 / 2) * t ^ 2) • q
    have hy0_sq : (y 0) ^ 2 ≤ t ^ 2 * (|u 0| + |q 0|) ^ 2 := by
      have : y 0 = t * u 0 + ((1 / 2) * t ^ 2) * q 0 := by simp [y]
      rw [this]; exact sq_lin_quad_le ht0 ht1
    have hy3_ge : (y 0) ^ 2 ≤ y 3 := by
      have h3 : y 3 = t * u 3 + ((1 / 2) * t ^ 2) * q 3 := by simp [y]
      have hq3 : -((1 / 2) * t ^ 2 * |q 3|) ≤ ((1 / 2) * t ^ 2) * q 3 := by
        nlinarith [neg_abs_le (q 3), sq_nonneg t]
      nlinarith [sq_nonneg t, sq_nonneg (|u 0| + |q 0|), abs_nonneg (q 3)]
    let c : H4 := mk4 (y 0) (max 0 (y 1)) (max 0 (y 2)) (y 3)
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      refine ⟨le_max_left _ _, le_max_left _ _, (sq_nonneg _).trans hy3_ge, ?_⟩
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3]
      linarith [Real.sqrt_nonneg (max 0 (y 1) * max 0 (y 2))]
    have hinf_le : Metric.infDist y counterexampleC ≤
        Real.sqrt (max 0 (-y 1) ^ 2 + max 0 (-y 2) ^ 2) := by
      refine (show Metric.infDist y counterexampleC ≤ ‖y - c‖ by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem).trans_eq ?_
      rw [fin4_norm_eq_sqrt]
      have hd0 : (y - c) 0 = 0 := by simp [c, mk4_0]
      have hd1 : (y - c) 1 = -max 0 (-y 1) := by simpa [c, mk4_1] using sub_max_zero_eq (y 1)
      have hd2 : (y - c) 2 = -max 0 (-y 2) := by simpa [c, mk4_2] using sub_max_zero_eq (y 2)
      have hd3 : (y - c) 3 = 0 := by simp [c, mk4_3]
      rw [hd0, hd1, hd2, hd3]; congr 1; ring
    have hinf_ge : Real.sqrt (max 0 (-y 1) ^ 2 + max 0 (-y 2) ^ 2) ≤
        Metric.infDist y counterexampleC := by
      have h1 := octantNorm_le_infDist y
      simp only [octantNorm, max_eq_left (show -y 3 ≤ 0 by nlinarith [sq_nonneg (y 0)]),
        zero_pow two_ne_zero, add_zero] at h1
      exact h1
    simp only [parabolicQuotG, hu2, mul_zero, add_zero]
    rw [show t • u + ((1 / 2) * t ^ 2) • q = y from rfl, le_antisymm hinf_le hinf_ge]
    have hy1 : y 1 = t * u 1 + ((1 / 2) * t ^ 2) * q 1 := by simp [y]
    have hy2 : y 2 = ((1 / 2) * t ^ 2) * q 2 := by simp [y, hu2]
    rw [hy1, hy2]
  rcases eq_or_lt_of_le hu1 with hu1_eq | hu1_pos
  · refine ⟨Real.sqrt (max 0 (-q 1) ^ 2 + max 0 (-q 2) ^ 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hev_eq] with t ht hEq
    have ht0 : 0 < t := ht
    have hr_pos : 0 < (1 / 2) * t ^ 2 := by positivity
    rw [hEq, ← hu1_eq, mul_zero, zero_add, max_zero_mul_neg hr_pos.le, max_zero_mul_neg hr_pos.le,
      show ((1 / 2) * t ^ 2 * max 0 (-q 1)) ^ 2 + ((1 / 2) * t ^ 2 * max 0 (-q 2)) ^ 2 =
        ((1 / 2) * t ^ 2) ^ 2 * (max 0 (-q 1) ^ 2 + max 0 (-q 2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]
    field_simp [ht0.ne']
  · refine ⟨max 0 (-q 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (div_pos hu1_pos (show (0 : ℝ) < |q 1| + 1 by positivity)),
      hev_eq] with t ⟨ht0, htδ⟩ hEq
    have hy1_pos : 0 ≤ t * u 1 + ((1 / 2) * t ^ 2) * q 1 := by
      have h1 : t * (|q 1| + 1) ≤ u 1 := (le_div_iff₀ (by positivity)).mp htδ.le
      nlinarith [neg_abs_le (q 1), abs_nonneg (q 1)]
    have hr_pos : 0 < (1 / 2) * t ^ 2 := by positivity
    rw [hEq, max_eq_left (show -(t * u 1 + ((1 / 2) * t ^ 2) * q 1) ≤ 0 by linarith),
      zero_pow two_ne_zero, zero_add, max_zero_mul_neg hr_pos.le,
      Real.sqrt_sq (mul_nonneg hr_pos.le (le_max_left _ _))]
    field_simp [ht0.ne']

private lemma parabolicQuotG_tendsto_case3 {u : H4} (hu1 : 0 < u 1) (hu2 : u 2 = 0)
    (hu3 : u 3 = 0) (q : H4) :
    Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (max 0 (-q 2) ^ 2 + max 0 (-q 3) ^ 2))) := by
  let L : ℝ := Real.sqrt (max 0 (-q 2) ^ 2 + max 0 (-q 3) ^ 2)
  let upper : ℝ → ℝ := fun t ↦
    Real.sqrt ((max 0 (-q 2) +
      2 * t * (u 0 + (t / 2) * q 0) ^ 4 / (u 1 + (t / 2) * q 1)) ^ 2 + max 0 (-q 3) ^ 2)
  have hupper_tend : Tendsto upper (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have ht0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hnum : Tendsto (fun t : ℝ ↦ 2 * t * (u 0 + (t / 2) * q 0) ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ u 0 + (t / 2) * q 0) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
        simpa using tendsto_const_nhds.add ((ht0.div_const 2).mul_const (q 0))
      simpa using (ht0.const_mul 2).mul (h1.pow 4)
    have hden : Tendsto (fun t : ℝ ↦ u 1 + (t / 2) * q 1) (𝓝[>] (0 : ℝ)) (𝓝 (u 1)) := by
      simpa using tendsto_const_nhds.add ((ht0.div_const 2).mul_const (q 1))
    have hfrac : Tendsto (fun t : ℝ ↦
        2 * t * (u 0 + (t / 2) * q 0) ^ 4 / (u 1 + (t / 2) * q 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      convert hnum.div hden hu1.ne' using 1
      rw [zero_div]
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    simpa using ((tendsto_const_nhds.add hfrac).pow 2).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    have hr_pos : 0 < (1 / 2) * t ^ 2 := by positivity
    set y : H4 := t • u + ((1 / 2) * t ^ 2) • q
    have hge := octantNorm_le_infDist y
    have hy2 : y 2 = ((1 / 2) * t ^ 2) * q 2 := by simp [y, hu2]
    have hy3 : y 3 = ((1 / 2) * t ^ 2) * q 3 := by simp [y, hu3]
    have h1 : ((1 / 2) * t ^ 2) * L ≤ octantNorm y := by
      rw [octantNorm, hy2, hy3, max_zero_mul_neg hr_pos.le, max_zero_mul_neg hr_pos.le,
        show ((1 / 2) * t ^ 2) * L = Real.sqrt (((1 / 2) * t ^ 2) ^ 2 *
          (max 0 (-q 2) ^ 2 + max 0 (-q 3) ^ 2)) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (max 0 (-y 1))])
    simp only [parabolicQuotG, hu2, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (h1.trans hge) (show (0 : ℝ) ≤ 2 / t ^ 2 by positivity)
    have hsimp : (2 / t ^ 2) * (((1 / 2) * t ^ 2) * L) = L := by field_simp [ht0.ne']
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hu1 (show (0 : ℝ) < |q 1| + 1 by positivity))]
      with t ⟨ht0, htδ⟩
    set r : ℝ := (1 / 2) * t ^ 2
    have hr_pos : 0 < r := by positivity
    set y : H4 := t • u + r • q
    have hden_pos : 0 < u 1 + (t / 2) * q 1 := by
      have h1 : t * (|q 1| + 1) ≤ u 1 := (le_div_iff₀ (by positivity)).mp htδ.le
      nlinarith [neg_abs_le (q 1), abs_nonneg (q 1)]
    have hy1_eq : y 1 = t * (u 1 + (t / 2) * q 1) := by simp [y, r]; ring
    have hy1_pos : 0 < y 1 := by rw [hy1_eq]; positivity
    have hy0_eq : y 0 = t * (u 0 + (t / 2) * q 0) := by simp [y, r]; ring
    have hy2_eq : y 2 = r * q 2 := by simp [y, hu2]
    have hy3_eq : y 3 = r * q 3 := by simp [y, hu3]
    let e : ℝ := (y 0) ^ 4 / y 1
    let c : H4 := mk4 (y 0) (y 1) (max 0 (y 2) + e) (max 0 (y 3))
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      refine ⟨hy1_pos.le, add_nonneg (le_max_left _ _) (by positivity), le_max_left _ _, ?_⟩
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3]
      have hprod : (y 0) ^ 4 ≤ y 1 * (max 0 (y 2) + e) := by
        have h1 : y 1 * e = (y 0) ^ 4 := mul_div_cancel₀ _ hy1_pos.ne'
        nlinarith [mul_nonneg hy1_pos.le (le_max_left (0 : ℝ) (y 2))]
      have hsq : (y 0) ^ 2 ≤ Real.sqrt (y 1 * (max 0 (y 2) + e)) :=
        Real.le_sqrt_of_sq_le (by simpa [show ((y 0) ^ 2) ^ 2 = (y 0) ^ 4 by ring] using hprod)
      linarith [le_max_left (0 : ℝ) (y 3)]
    have hdist : Metric.infDist y counterexampleC ≤ ‖y - c‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
    have he_div : e / r = 2 * t * (u 0 + (t / 2) * q 0) ^ 4 / (u 1 + (t / 2) * q 1) := by
      dsimp only [e, r]; rw [hy0_eq, hy1_eq]; field_simp [ht0.ne', hden_pos.ne']
    have hnorm : ‖y - c‖ = r * upper t := by
      rw [fin4_norm_eq_sqrt]
      have hd0 : (y - c) 0 = 0 := by simp [c, mk4_0]
      have hd1 : (y - c) 1 = 0 := by simp [c, mk4_1]
      have hd2 : (y - c) 2 = -(r * (max 0 (-q 2) + e / r)) := by
        have hsub := sub_max_zero_eq (y 2)
        have hm : max 0 (-y 2) = r * max 0 (-q 2) := by rw [hy2_eq, max_zero_mul_neg hr_pos.le]
        have he_eq : e = r * (e / r) := (mul_div_cancel₀ e hr_pos.ne').symm
        simp only [PiLp.sub_apply, c, mk4_2]; linarith
      have hd3 : (y - c) 3 = -(r * max 0 (-q 3)) := by
        have hsub := sub_max_zero_eq (y 3)
        have hm : max 0 (-y 3) = r * max 0 (-q 3) := by rw [hy3_eq, max_zero_mul_neg hr_pos.le]
        simp only [PiLp.sub_apply, c, mk4_3]; linarith
      rw [hd0, hd1, hd2, hd3, zero_pow two_ne_zero, zero_add, zero_add,
        show (-(r * (max 0 (-q 2) + e / r))) ^ 2 + (-(r * max 0 (-q 3))) ^ 2 =
          r ^ 2 * ((max 0 (-q 2) + e / r) ^ 2 + max 0 (-q 3) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le, he_div]
    simp only [parabolicQuotG, hu2, mul_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left (hdist.trans_eq hnorm) (by positivity)).trans_eq ?_
    dsimp only [r]; field_simp [ht0.ne']

private def case4Set (a : ℝ) : Set H3 :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 2 * a ^ 2 ≤ Real.sqrt (v 0 * v 1) + v 2}

private lemma case4Set_nonempty (a : ℝ) : (case4Set a).Nonempty := by
  refine ⟨mk3 0 0 (2 * a ^ 2), ?_⟩
  simp only [case4Set, Set.mem_ofPred_eq, mk3_0, mk3_1, mk3_2, mul_zero, Real.sqrt_zero, zero_add]
  exact ⟨le_rfl, le_rfl, by positivity, le_rfl⟩

private lemma parabolicQuotG_tendsto_case4 {u : H4} (hu1 : u 1 = 0) (hu2 : u 2 = 0)
    (hu3 : u 3 = 0) (q : H4) :
    Tendsto (fun t ↦ parabolicQuotG u t q) (𝓝[>] (0 : ℝ))
      (𝓝 (Metric.infDist (mk3 (q 1) (q 2) (q 3)) (case4Set (u 0)))) := by
  let q₃ : H3 := mk3 (q 1) (q 2) (q 3)
  let D : ℝ := Metric.infDist q₃ (case4Set (u 0))
  have hD_nonneg : 0 ≤ D := Metric.infDist_nonneg
  let ρ : ℝ → ℝ := fun t ↦ (t / 2) * (D + |q 0|)
  let μ : ℝ → ℝ := fun t ↦ 2 * ρ t * (2 * |u 0| + ρ t)
  let η : ℝ → ℝ := fun t ↦ max 0 (2 * (u 0 + (t / 2) * q 0) ^ 2 - 2 * (u 0) ^ 2)
  have ht0_tend : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hμ_tend : Tendsto (fun t ↦ D - μ t) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    have hρ : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [ρ] using (ht0_tend.div_const 2).mul_const (D + |q 0|)
    have hμ0 : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [μ] using (hρ.const_mul 2).mul (tendsto_const_nhds.add hρ)
    simpa using tendsto_const_nhds.sub hμ0
  have hη_tend : Tendsto (fun t ↦ D + η t) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    have ha : Tendsto (fun t : ℝ ↦ u 0 + (t / 2) * q 0) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
      simpa using tendsto_const_nhds.add ((ht0_tend.div_const 2).mul_const (q 0))
    have h1 : Tendsto (fun t : ℝ ↦ 2 * (u 0 + (t / 2) * q 0) ^ 2 - 2 * (u 0) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub := ((ha.pow 2).const_mul 2).sub (tendsto_const_nhds (x := 2 * (u 0) ^ 2))
      rwa [sub_self] at hsub
    have hη0 : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [η] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
    simpa using tendsto_const_nhds.add hη0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hμ_tend hη_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    set r : ℝ := (1 / 2) * t ^ 2
    have hr_pos : 0 < r := by positivity
    have hρ_nonneg : 0 ≤ ρ t := by dsimp only [ρ]; positivity
    have hμ_nonneg : 0 ≤ μ t := by dsimp only [μ]; positivity
    set y : H4 := t • u + r • q
    simp only [parabolicQuotG, hu2, mul_zero, add_zero]
    rw [show (2 / t ^ 2) * Metric.infDist y counterexampleC =
        r⁻¹ * Metric.infDist y counterexampleC by dsimp only [r]; field_simp [ht0.ne'],
      le_inv_mul_iff₀ hr_pos]
    refine (Metric.le_infDist ⟨0, zero_mem_counterexampleC⟩).mpr fun c hc ↦ ?_
    rw [dist_eq_norm]
    by_cases hbig : D ≤ r⁻¹ * ‖y - c‖
    · have hmul := mul_le_mul_of_nonneg_left (show D - μ t ≤ r⁻¹ * ‖y - c‖ by linarith) hr_pos.le
      rwa [mul_inv_cancel_left₀ hr_pos.ne'] at hmul
    · push Not at hbig
      rcases mem_counterexampleC_iff.mp hc with ⟨hc1, hc2, hc3, hc0⟩
      set β : ℝ := c 1 / r
      set γ : ℝ := c 2 / r
      set δ : ℝ := c 3 / r
      have hy0 : y 0 = t * u 0 + r * q 0 := by simp [y]
      have hy1 : y 1 = r * q 1 := by simp [y, hu1]
      have hy2 : y 2 = r * q 2 := by simp [y, hu2]
      have hy3 : y 3 = r * q 3 := by simp [y, hu3]
      have hdiff0 : |c 0 - y 0| ≤ r * D := by
        have h2 : ‖y - c‖ ≤ r * D := by
          have := mul_le_mul_of_nonneg_left hbig.le hr_pos.le
          rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
        exact (abs_sub_comm (c 0) (y 0) ▸ abs_coord_le_norm4 (y - c) 0).trans h2
      have hct : |c 0 / t - u 0| ≤ ρ t := by
        have h1 : |c 0 - t * u 0| ≤ r * (D + |q 0|) := by
          calc |c 0 - t * u 0| = |(c 0 - y 0) + r * q 0| := by congr 1; linarith
            _ ≤ |c 0 - y 0| + |r * q 0| := abs_add_le _ _
            _ = |c 0 - y 0| + r * |q 0| := by rw [abs_mul, abs_of_pos hr_pos]
            _ ≤ r * (D + |q 0|) := by linarith
        rw [show c 0 / t - u 0 = (c 0 - t * u 0) / t by field_simp [ht0.ne'],
          abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
        exact h1.trans_eq (by dsimp only [r, ρ]; ring)
      have hsq_diff : 2 * (u 0) ^ 2 - 2 * (c 0 / t) ^ 2 ≤ μ t := by
        have h1 : |u 0 - c 0 / t| ≤ ρ t := by rwa [abs_sub_comm]
        have h2 : |u 0 + c 0 / t| ≤ 2 * |u 0| + ρ t := by
          calc |u 0 + c 0 / t| = |2 * u 0 + (c 0 / t - u 0)| := by congr 1; ring
            _ ≤ |2 * u 0| + |c 0 / t - u 0| := abs_add_le _ _
            _ = 2 * |u 0| + |c 0 / t - u 0| := by rw [abs_mul, abs_of_pos two_pos]
            _ ≤ 2 * |u 0| + ρ t := by linarith
        have h3 : 2 * (u 0) ^ 2 - 2 * (c 0 / t) ^ 2 ≤
            2 * |u 0 - c 0 / t| * |u 0 + c 0 / t| := by
          calc 2 * (u 0) ^ 2 - 2 * (c 0 / t) ^ 2
              = 2 * (u 0 - c 0 / t) * (u 0 + c 0 / t) := by ring
            _ ≤ |2 * (u 0 - c 0 / t) * (u 0 + c 0 / t)| := le_abs_self _
            _ = 2 * |u 0 - c 0 / t| * |u 0 + c 0 / t| := by
                rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg (u 0 - c 0 / t), abs_nonneg (u 0 + c 0 / t)]
      have hc0_div : 2 * (c 0 / t) ^ 2 ≤ Real.sqrt (β * γ) + δ := by
        have h1 := div_le_div_of_nonneg_right hc0 hr_pos.le
        have hl : (c 0) ^ 2 / r = 2 * (c 0 / t) ^ 2 := by dsimp only [r]; field_simp [ht0.ne']
        have hr_eq : (Real.sqrt (c 1 * c 2) + c 3) / r = Real.sqrt (β * γ) + δ := by
          rw [add_div]; congr 1
          rw [show β * γ = (c 1 * c 2) / r ^ 2 by dsimp only [β, γ]; ring,
            Real.sqrt_div (mul_nonneg hc1 hc2), Real.sqrt_sq hr_pos.le]
        linarith
      let v : H3 := mk3 β γ (δ + μ t)
      have hv_mem : v ∈ case4Set (u 0) := by
        simp only [case4Set, Set.mem_ofPred_eq, v, mk3_0, mk3_1, mk3_2]
        exact ⟨div_nonneg hc1 hr_pos.le, div_nonneg hc2 hr_pos.le,
          add_nonneg (div_nonneg hc3 hr_pos.le) hμ_nonneg, by linarith⟩
      have hD_le : D ≤ ‖q₃ - v‖ := by
        simpa [dist_eq_norm, D] using Metric.infDist_le_dist_of_mem hv_mem
      have htri : ‖q₃ - v‖ ≤ ‖q₃ - mk3 β γ δ‖ + μ t := by
        rw [show q₃ - v = (q₃ - mk3 β γ δ) - EuclideanSpace.single (2 : Fin 3) (μ t) by
          ext i; fin_cases i <;> simp [q₃, v, mk3_0, mk3_1, mk3_2]; ring]
        simpa [Real.norm_of_nonneg hμ_nonneg] using
          norm_sub_le (q₃ - mk3 β γ δ) (EuclideanSpace.single (2 : Fin 3) (μ t))
      have htail : r * ‖q₃ - mk3 β γ δ‖ ≤ ‖y - c‖ := by
        rw [fin3_norm_eq_sqrt, fin4_norm_eq_sqrt,
          show r * Real.sqrt _ = Real.sqrt (r ^ 2 * ((q₃ - mk3 β γ δ) 0 ^ 2 +
            (q₃ - mk3 β γ δ) 1 ^ 2 + (q₃ - mk3 β γ δ) 2 ^ 2)) by
              rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (y - c) 1 = r * (q 1 - β) := by
          simp only [PiLp.sub_apply, hy1, β]; field_simp [hr_pos.ne']
        have h2 : (y - c) 2 = r * (q 2 - γ) := by
          simp only [PiLp.sub_apply, hy2, γ]; field_simp [hr_pos.ne']
        have h3 : (y - c) 3 = r * (q 3 - δ) := by
          simp only [PiLp.sub_apply, hy3, δ]; field_simp [hr_pos.ne']
        rw [h1, h2, h3]
        simp only [PiLp.sub_apply, q₃, mk3_0, mk3_1, mk3_2, mul_pow]
        linarith only [sq_nonneg (y 0 - c 0)]
      nlinarith only [hD_le, htri, htail, hr_pos]
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    set r : ℝ := (1 / 2) * t ^ 2
    have hr_pos : 0 < r := by positivity
    have hη_nonneg : 0 ≤ η t := le_max_left _ _
    set y : H4 := t • u + r • q
    simp only [parabolicQuotG, hu2, mul_zero, add_zero]
    rw [show (2 / t ^ 2) * Metric.infDist y counterexampleC =
        r⁻¹ * Metric.infDist y counterexampleC by dsimp only [r]; field_simp [ht0.ne']]
    suffices hsub : r⁻¹ * Metric.infDist y counterexampleC - η t ≤ D by linarith
    refine (Metric.le_infDist (case4Set_nonempty (u 0))).mpr fun v hv ↦ ?_
    rcases hv with ⟨hv0, hv1, hv2, hv_ineq⟩
    let c : H4 := mk4 (y 0) (r * v 0) (r * v 1) (r * (v 2 + η t))
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3]
      refine ⟨mul_nonneg hr_pos.le hv0, mul_nonneg hr_pos.le hv1,
        mul_nonneg hr_pos.le (add_nonneg hv2 hη_nonneg), ?_⟩
      have hy0_sq : (y 0) ^ 2 = r * (2 * (u 0 + (t / 2) * q 0) ^ 2) := by
        have hy0 : y 0 = t * (u 0 + (t / 2) * q 0) := by simp [y, r]; ring
        rw [hy0]; dsimp only [r]; ring
      have hsqrt : Real.sqrt (r * v 0 * (r * v 1)) = r * Real.sqrt (v 0 * v 1) := by
        rw [show r * v 0 * (r * v 1) = r ^ 2 * (v 0 * v 1) by ring,
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
      rw [hy0_sq, hsqrt]
      have hη_ge : 2 * (u 0 + (t / 2) * q 0) ^ 2 - 2 * (u 0) ^ 2 ≤ η t := le_max_right _ _
      nlinarith only [hr_pos, hv_ineq, hη_ge]
    have hdist : Metric.infDist y counterexampleC ≤ ‖y - c‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
    have hnorm : ‖y - c‖ = r * ‖q₃ - (v + EuclideanSpace.single (2 : Fin 3) (η t))‖ := by
      rw [fin4_norm_eq_sqrt, fin3_norm_eq_sqrt,
        show r * Real.sqrt _ = Real.sqrt (r ^ 2 * (_ ^ 2 + _ ^ 2 + _ ^ 2)) by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]]
      congr 1
      have hd0 : (y - c) 0 = 0 := by simp [c, mk4_0]
      have hd1 : (y - c) 1 = r * (q 1 - v 0) := by simp [y, c, mk4_1, hu1]; ring
      have hd2 : (y - c) 2 = r * (q 2 - v 1) := by simp [y, c, mk4_2, hu2]; ring
      have hd3 : (y - c) 3 = r * (q 3 - (v 2 + η t)) := by simp [y, c, mk4_3, hu3]; ring
      rw [hd0, hd1, hd2, hd3]; simp [q₃, mk3_0, mk3_1, mk3_2]; ring
    have htri : ‖q₃ - (v + EuclideanSpace.single (2 : Fin 3) (η t))‖ ≤ ‖q₃ - v‖ + η t := by
      rw [show q₃ - (v + EuclideanSpace.single (2 : Fin 3) (η t)) =
          (q₃ - v) - EuclideanSpace.single (2 : Fin 3) (η t) by abel]
      simpa [Real.norm_of_nonneg hη_nonneg] using
        norm_sub_le (q₃ - v) (EuclideanSpace.single (2 : Fin 3) (η t))
    have hle := mul_le_mul_of_nonneg_left (hdist.trans_eq hnorm) (inv_pos.mpr hr_pos).le
    rw [inv_mul_cancel_left₀ hr_pos.ne'] at hle
    rw [dist_eq_norm]; linarith

/-- The outer function `counterexampleG` is parabolically epi-differentiable at `0` for every
direction `u` in its critical cone `K_g(0, ȳ)`. -/
theorem counterexampleG_isParabolicallyEpiDiff {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ VariationalAnalysis.criticalCone counterexampleG 0 counterexampleYBar) :
    VariationalAnalysis.IsParabolicallyEpiDiffAtFor counterexampleG 0 u := by
  refine isParabolicallyEpiDiff_of_forall_tendsto hu fun q ↦ ?_
  rcases (mem_criticalCone_counterexampleG_iff u).mp hu with ⟨hu1, hu2, hu3⟩
  rcases lt_or_eq_of_le hu2 with hu2_lt | hu2_eq
  · exact ⟨-q 2, parabolicQuotG_tendsto_case1 hu1 hu2_lt hu3 q⟩
  · rcases lt_or_eq_of_le hu3 with hu3_pos | hu3_eq
    · exact parabolicQuotG_tendsto_case2 hu1 hu2_eq hu3_pos q
    · rcases lt_or_eq_of_le hu1 with hu1_pos | hu1_eq
      · exact ⟨Real.sqrt (max 0 (-q 2) ^ 2 + max 0 (-q 3) ^ 2),
          parabolicQuotG_tendsto_case3 hu1_pos hu2_eq hu3_eq.symm q⟩
      · exact ⟨Metric.infDist (mk3 (q 1) (q 2) (q 3)) (case4Set (u 0)),
          parabolicQuotG_tendsto_case4 hu1_eq.symm hu2_eq hu3_eq.symm q⟩

/-! ### 8. Failure of Strong Parabolic Regularity for `counterexamplePsi` at `(0, v̄)` -/

private def critDirW : H3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma critDirW_mem_criticalCone :
    critDirW ∈ VariationalAnalysis.criticalCone counterexamplePsi 0 counterexampleVBar := by
  rw [VariationalAnalysis.mem_criticalCone_iff, inner_vBar]
  have hw2 : critDirW 2 = 0 := by simp [critDirW]
  rw [hw2, neg_zero, EReal.coe_zero]
  refine le_antisymm ?_ ?_
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
        (Filter.Eventually.of_forall ht_pos)
    have hcomp : VariationalAnalysis.subderiv counterexamplePsi 0 critDirW ≤
        Filter.liminf (fun k ↦ ((t k)⁻¹ : ℝ) * (counterexamplePsi (0 + t k • critDirW) +
          (-(counterexamplePsi 0).toReal : ℝ))) atTop := by
      rw [VariationalAnalysis.subderiv_def, Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun _ ha ↦ (ht_nhds.prodMk tendsto_const_nhds).eventually ha
    refine hcomp.trans ?_
    have htend0 : Tendsto (fun k ↦ ((t k : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
      (continuous_coe_real_ereal.tendsto 0).comp ht_zero
    rw [← htend0.liminf_eq]
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    rw [zero_add, counterexamplePsi_zero, counterexamplePsi_apply, counterexampleG_apply,
      EReal.toReal_zero, neg_zero, EReal.coe_zero, add_zero, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    let c : H4 := mk4 (t k) 0 0 ((t k) ^ 2)
    have hc_mem : c ∈ counterexampleC := by
      rw [mem_counterexampleC_iff]
      simp only [c, mk4_0, mk4_1, mk4_2, mk4_3, mul_zero, Real.sqrt_zero, zero_add]
      exact ⟨le_rfl, le_rfl, sq_nonneg _, le_rfl⟩
    have hdist : Metric.infDist (counterexampleF (t k • critDirW)) counterexampleC ≤
        ‖counterexampleF (t k • critDirW) - c‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hc_mem
    have hnorm : ‖counterexampleF (t k • critDirW) - c‖ = (t k) ^ 2 := by
      rw [fin4_norm_eq_sqrt]
      have h0 : (counterexampleF (t k • critDirW) - c) 0 = 0 := by simp [critDirW, c, mk4_0]
      have h1 : (counterexampleF (t k • critDirW) - c) 1 = 0 := by simp [critDirW, c, mk4_1]
      have h2 : (counterexampleF (t k • critDirW) - c) 2 = 0 := by simp [critDirW, c, mk4_2]
      have h3 : (counterexampleF (t k • critDirW) - c) 3 = -(t k) ^ 2 := by
        simp [critDirW, c, mk4_3]
      rw [h0, h1, h2, h3]; simp [Real.sqrt_sq (sq_nonneg (t k))]
    have htk := ht_pos k
    exact (mul_le_mul_of_nonneg_left (hdist.trans_eq hnorm) (inv_pos.mpr htk).le).trans_eq
      (by field_simp [htk.ne'])
  · have hfr := VariationalAnalysis.inner_le_subderiv_of_mem_innerFrechetSubdiff
      (VariationalAnalysis.proximalSubdiff_subset_innerFrechetSubdiff counterexamplePsi 0
        vBar_mem_proximalSubdiff_psi) critDirW
    simpa [inner_vBar, hw2] using hfr

private lemma secondSubderiv_psi_critDirW :
    VariationalAnalysis.secondSubderiv counterexamplePsi 0 counterexampleVBar critDirW = 0 := by
  refine le_antisymm ?_ ?_
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let wSeq : ℕ → H3 := fun k ↦ mk3 1 (Real.sqrt (t k)) (t k * Real.sqrt (t k))
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (t k)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp ht_zero
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    have hw_tend : Tendsto wSeq atTop (𝓝 critDirW) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (show Tendsto (fun k ↦ Real.sqrt (t k) + t k * Real.sqrt (t k)) atTop (𝓝 0) by
          simpa using hsqrt_zero.add (ht_zero.mul hsqrt_zero))
      rw [fin3_norm_eq_sqrt]
      have h0 : (wSeq k - critDirW) 0 = 0 := by simp [wSeq, critDirW, mk3_0]
      have h1 : (wSeq k - critDirW) 1 = Real.sqrt (t k) := by simp [wSeq, critDirW, mk3_1]
      have h2 : (wSeq k - critDirW) 2 = t k * Real.sqrt (t k) := by simp [wSeq, critDirW, mk3_2]
      rw [h0, h1, h2, zero_pow two_ne_zero, zero_add, Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg (ht_pos k).le (Real.sqrt_nonneg (t k)), Real.sqrt_nonneg (t k)]
    refine (VariationalAnalysis.secondSubderiv_le_liminf_seq
      (f := counterexamplePsi) (xBar := 0) (v := counterexampleVBar) (w := critDirW)
      (by simp) (by simp)
      ht_pos ht_zero hw_tend).trans ?_
    have hquot : ∀ k, VariationalAnalysis.secondDiffQuotient counterexamplePsi 0
        counterexampleVBar (t k) (wSeq k) = ((2 * Real.sqrt (t k) : ℝ) : EReal) := fun k ↦ by
      have htk := ht_pos k
      have hmem : counterexampleF (t k • wSeq k) ∈ counterexampleC := by
        rw [mem_counterexampleC_iff]
        have h0 : counterexampleF (t k • wSeq k) 0 = t k := by simp [wSeq, mk3_0]
        have h1 : counterexampleF (t k • wSeq k) 1 = t k * Real.sqrt (t k) := by
          simp [wSeq, mk3_1]
        have h2 : counterexampleF (t k • wSeq k) 2 = (t k) ^ 2 * Real.sqrt (t k) := by
          simp [wSeq, mk3_2]; ring
        rw [h0, h1, h2, counterexampleF_apply_three]
        refine ⟨by positivity, by positivity, le_rfl, ?_⟩
        rw [add_zero, show t k * Real.sqrt (t k) * ((t k) ^ 2 * Real.sqrt (t k)) =
            ((t k) ^ 2) ^ 2 by nlinarith [Real.sq_sqrt htk.le, pow_nonneg htk.le 2],
          Real.sqrt_sq (sq_nonneg (t k))]
      rw [VariationalAnalysis.secondDiffQuotient_apply, zero_add, counterexamplePsi_zero,
        counterexamplePsi_apply, counterexampleG_apply, Metric.infDist_zero_of_mem hmem,
        EReal.toReal_zero, inner_vBar, neg_zero, zero_sub, ← EReal.coe_add, ← EReal.coe_mul]
      congr 1; simp only [wSeq, mk3_2, zero_add]; field_simp [htk.ne']
    simp_rw [hquot]
    have htend2 : Tendsto (fun k ↦ 2 * Real.sqrt (t k)) atTop (𝓝 0) := by
      simpa using hsqrt_zero.const_mul 2
    have htend0 : Tendsto (fun k ↦ ((2 * Real.sqrt (t k) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
      (continuous_coe_real_ereal.tendsto 0).comp htend2
    rw [htend0.liminf_eq]
  · rw [VariationalAnalysis.secondSubderiv_eq_liminf_secondDiffQuotient
      (by simp) (by simp)]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
    have ht0 : (0 : ℝ) < p.1 := ht
    rw [VariationalAnalysis.secondDiffQuotient_apply, zero_add, counterexamplePsi_zero,
      counterexamplePsi_apply, counterexampleG_apply, EReal.toReal_zero, inner_vBar, neg_zero,
      zero_sub, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonneg (by positivity) ?_
    have hge := neg_coord2_le_infDist (counterexampleF (p.1 • p.2))
    have hF2 : counterexampleF (p.1 • p.2) 2 = p.1 * p.2 2 := by simp [map_smul]
    rw [hF2] at hge
    linarith

private lemma parabolicSubderiv_psi_add_inner_pos (z : H3) :
    (0 : EReal) < VariationalAnalysis.parabolicSubderiv counterexamplePsi 0 critDirW z +
      (-(⟪z, counterexampleVBar⟫_ℝ) : ℝ) := by
  let K : ℝ := max 1 (|z 0| + |z 1| + |z 2| + 1)
  have hK_ge : 1 ≤ K := le_max_left _ _
  let L : ℝ := K + 1
  have hL_eq : L = K + 1 := rfl
  have hL_pos : 0 < L := by linarith
  let ε : ℝ := 1 / (32 * L)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 64 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpointwise : ∀ t ∈ Ioo (0 : ℝ) (1 / (2 * L)), ∀ z' ∈ Metric.ball z 1,
      ε ≤ (2 / t ^ 2) * Metric.infDist (counterexampleF (t • critDirW + ((1 / 2) * t ^ 2) • z'))
        counterexampleC + z' 2 := fun t ⟨ht0, htL⟩ z' hz' ↦ by
    set r : ℝ := (1 / 2) * t ^ 2
    have hr_pos : 0 < r := by positivity
    set y : H4 := counterexampleF (t • critDirW + r • z')
    have hnorm_z' : ‖z' - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
    have hz_coord : ∀ i : Fin 3, |z' i| ≤ K := fun i ↦ by
      have h1 : |z' i - z i| ≤ 1 := (abs_coord_le_norm3 (z' - z) i).trans hnorm_z'.le
      have h2 : |z 0| + |z 1| + |z 2| + 1 ≤ K := le_max_right _ _
      have h3 := abs_sub_abs_le_abs_sub (z' i) (z i)
      have hz_i : |z i| ≤ |z 0| + |z 1| + |z 2| := by
        simpa [Fin.sum_univ_three] using Finset.single_le_sum (f := fun j : Fin 3 ↦ |z j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith only [h1, h2, h3, hz_i]
    rw [show (2 / t ^ 2) * Metric.infDist y counterexampleC =
        r⁻¹ * Metric.infDist y counterexampleC by dsimp only [r]; field_simp [ht0.ne']]
    suffices hinf : r * (ε - z' 2) ≤ Metric.infDist y counterexampleC by
      have hmul := mul_le_mul_of_nonneg_left hinf (inv_pos.mpr hr_pos).le
      rw [inv_mul_cancel_left₀ hr_pos.ne'] at hmul; linarith only [hmul]
    refine (Metric.le_infDist ⟨0, zero_mem_counterexampleC⟩).mpr fun c hc ↦ ?_
    rw [dist_eq_norm]; by_contra hlt; push Not at hlt
    set N : ℝ := r⁻¹ * ‖y - c‖
    have hN_nn : 0 ≤ N := by positivity
    have hN_lt : N + z' 2 < ε := by
      have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr_pos)
      rw [inv_mul_cancel_left₀ hr_pos.ne'] at hmul; linarith only [hmul]
    rcases mem_counterexampleC_iff.mp hc with ⟨hc1, hc2, hc3, hc0⟩
    set β : ℝ := c 1 / r
    set γ : ℝ := c 2 / r
    set δ : ℝ := c 3 / r
    have hγ : 0 ≤ γ := by positivity
    have hy0 : y 0 = t + r * z' 0 := by simp [y, critDirW]
    have hy1 : y 1 = r * z' 1 := by simp [y, critDirW]
    have hy2 : y 2 = r * z' 2 := by simp [y, critDirW]
    have hy3 : y 3 = 0 := counterexampleF_apply_three _
    have hN_ge_coord : ∀ a : ℝ, a ≤ ‖y - c‖ → r⁻¹ * a ≤ N := fun a ha ↦
      mul_le_mul_of_nonneg_left ha (inv_pos.mpr hr_pos).le
    have hγ_sub : γ - z' 2 ≤ N := by
      have h1 : r * (γ - z' 2) ≤ |y 2 - c 2| := by
        rw [abs_sub_comm, hy2, show c 2 - r * z' 2 = r * (γ - z' 2) by
          dsimp only [γ]; field_simp [hr_pos.ne']]
        exact le_abs_self _
      have h2 := hN_ge_coord _ (h1.trans (abs_coord_le_norm4 (y - c) 2))
      rwa [inv_mul_cancel_left₀ hr_pos.ne'] at h2
    have hγ_lt : γ < ε := by linarith only [hγ_sub, hN_lt]
    have hN_lt_L : N < L := by
      linarith only [hN_lt, hε_le, hL_eq, neg_abs_le (z' 2), hz_coord 2]
    have htL_le : t * L ≤ 1 / 2 := by
      have h1 : t * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp htL.le
      linarith only [h1]
    have hc0_ge : (1 / 2) * t ≤ c 0 := by
      have h0_bound : |y 0 - c 0| ≤ r * N := by
        have h1 := mul_le_mul_of_nonneg_left
          (hN_ge_coord _ (abs_coord_le_norm4 (y - c) 0)) hr_pos.le
        rwa [mul_inv_cancel_left₀ hr_pos.ne'] at h1
      have hrL : r * L ≤ (1 / 4) * t := by
        have hr_def : r = (1 / 2) * t ^ 2 := rfl
        nlinarith only [hr_def, ht0, htL_le]
      have hrN : r * N ≤ (1 / 4) * t := by nlinarith only [hrL, hr_pos, hN_lt_L]
      have hrz0 : r * (-z' 0) ≤ (1 / 4) * t := by
        have hle : -z' 0 ≤ K := by linarith only [neg_abs_le (z' 0), hz_coord 0]
        nlinarith only [hrL, hr_pos, hle, hL_eq]
      linarith only [hy0, (le_abs_self (y 0 - c 0)).trans h0_bound, hrN, hrz0]
    have hhalf_le : 1 / 2 ≤ Real.sqrt (β * γ) + δ := by
      have h1 : (1 / 2) * r ≤ Real.sqrt (c 1 * c 2) + c 3 := by
        have hr_def : r = (1 / 2) * t ^ 2 := rfl
        exact (show (1 / 2) * r ≤ (c 0) ^ 2 by nlinarith only [hr_def, ht0, hc0_ge]).trans hc0
      have h2 : (Real.sqrt (c 1 * c 2) + c 3) / r = Real.sqrt (β * γ) + δ := by
        rw [add_div]; congr 1
        rw [show β * γ = (c 1 * c 2) / r ^ 2 by dsimp only [β, γ]; ring,
          Real.sqrt_div (mul_nonneg hc1 hc2), Real.sqrt_sq hr_pos.le]
      have h3 := div_le_div_of_nonneg_right h1 hr_pos.le
      rwa [mul_div_cancel_right₀ _ hr_pos.ne', h2] at h3
    have hβ_le : β ≤ 2 * L := by
      have h1 : |z' 1 - β| ≤ N := by
        have h2 : |y 1 - c 1| = r * |z' 1 - β| := by
          rw [hy1, show r * z' 1 - c 1 = r * (z' 1 - β) by dsimp only [β]; field_simp [hr_pos.ne'],
            abs_mul, abs_of_pos hr_pos]
        have h3 := hN_ge_coord _ (h2 ▸ abs_coord_le_norm4 (y - c) 1)
        rwa [inv_mul_cancel_left₀ hr_pos.ne'] at h3
      have h2 := abs_sub_comm β (z' 1) ▸ le_abs_self (β - z' 1)
      linarith only [h1, h2, le_abs_self (z' 1), hz_coord 1, hN_lt_L, hL_eq]
    have hsqrt_le : Real.sqrt (β * γ) ≤ 1 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hprod := mul_le_mul hβ_le hγ_lt.le hγ (by positivity)
      have hsimp : (2 * L) * ε = 1 / 16 := by dsimp only [ε]; field_simp [hL_pos.ne']; ring
      linarith only [hprod, hsimp]
    have hδ_ge : 1 / 4 ≤ δ := by linarith only [hhalf_le, hsqrt_le]
    have hN_sq : (z' 2 - γ) ^ 2 + δ ^ 2 ≤ N ^ 2 := by
      have h1 : (r * (z' 2 - γ)) ^ 2 + (r * δ) ^ 2 ≤ ‖y - c‖ ^ 2 := by
        rw [fin4_norm_sq]
        have h2 : (y - c) 2 = r * (z' 2 - γ) := by
          simp only [PiLp.sub_apply, hy2, γ]; field_simp [hr_pos.ne']
        have h3 : (y - c) 3 = -(r * δ) := by
          simp only [PiLp.sub_apply, hy3, δ, zero_sub]; field_simp [hr_pos.ne']
        rw [h2, h3, neg_sq]
        linarith only [sq_nonneg ((y - c) 0), sq_nonneg ((y - c) 1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (sq_pos_of_pos hr_pos)).le
      have hNsq : N ^ 2 = (r ^ 2)⁻¹ * ‖y - c‖ ^ 2 := by dsimp only [N]; ring
      have hl : (r ^ 2)⁻¹ * ((r * (z' 2 - γ)) ^ 2 + (r * δ) ^ 2) = (z' 2 - γ) ^ 2 + δ ^ 2 := by
        field_simp [hr_pos.ne']
      linarith only [h2, hNsq, hl]
    by_cases hz2_nn : 0 ≤ z' 2
    · have hN_ge : 1 / 4 ≤ N := by nlinarith only [hN_sq, hδ_ge, sq_nonneg (z' 2 - γ), hN_nn]
      linarith only [hN_ge, hz2_nn, hN_lt, hε_le]
    · push Not at hz2_nn
      have hsq_ge : (z' 2) ^ 2 + 1 / 16 ≤ N ^ 2 := by nlinarith only [hN_sq, hδ_ge, hγ, hz2_nn]
      have hprod_lt : (N + z' 2) * (N - z' 2) < 1 / 16 := by
        have hsum_nn : 0 ≤ N + z' 2 := by linarith only [hγ_sub, hγ]
        have hdiff_lt : N - z' 2 < 2 * L := by
          linarith only [hN_lt_L, neg_abs_le (z' 2), hz_coord 2, hL_eq]
        have hdiff_pos : 0 < N - z' 2 := by linarith only [hN_nn, hz2_nn]
        have hsimp : ε * (2 * L) = 1 / 16 := by dsimp only [ε]; field_simp [hL_pos.ne']; ring
        nlinarith only [hsum_nn, hN_lt, hdiff_pos, hdiff_lt, hsimp]
      nlinarith only [hsq_ge, hprod_lt]
  have hsd_w : VariationalAnalysis.subderiv counterexamplePsi 0 critDirW = 0 := by
    have h := VariationalAnalysis.mem_criticalCone_iff.mp critDirW_mem_criticalCone
    rw [inner_vBar] at h; simpa [critDirW] using h
  have hlb : ((ε / 2 - z 2 : ℝ) : EReal) ≤
      VariationalAnalysis.parabolicSubderiv counterexamplePsi 0 critDirW z := by
    rw [VariationalAnalysis.parabolicSubderiv_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * L) by positivity))
      (Metric.ball_mem_nhds z (lt_min one_pos (show (0 : ℝ) < ε / 2 by linarith)))]
      with p ⟨hp1, hp2⟩
    have hp2_eps : |p.2 2 - z 2| ≤ ε / 2 := by
      have h1 : ‖p.2 - z‖ < ε / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hp2
      exact (abs_coord_le_norm3 (p.2 - z) 2).trans h1.le
    have hpw := hpointwise p.1 hp1 p.2 (Metric.ball_subset_ball (min_le_left _ _) hp2)
    rw [VariationalAnalysis.parabolicDiffQuotient_apply, zero_add, counterexamplePsi_zero,
      counterexamplePsi_apply, counterexampleG_apply, EReal.toReal_zero, hsd_w, EReal.toReal_zero,
      mul_zero, sub_zero, neg_zero, EReal.coe_zero, add_zero, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    linarith [(abs_le.mp hp2_eps).2]
  have hadd := add_le_add hlb (le_rfl : (z 2 : EReal) ≤ (z 2 : EReal))
  rw [← EReal.coe_add, show ε / 2 - z 2 + z 2 = ε / 2 by ring] at hadd
  rw [show -(⟪z, counterexampleVBar⟫_ℝ) = z 2 by rw [real_inner_comm, inner_vBar, neg_neg]]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hadd

/-- The composite function `counterexamplePsi` is NOT strongly parabolically regular at
`(0, v̄)`. -/
theorem not_isParabolicallyRegularAtFor_counterexamplePsi :
    ¬ VariationalAnalysis.IsParabolicallyRegularAtFor counterexamplePsi 0 counterexampleVBar := by
  intro hreg
  rw [VariationalAnalysis.isParabolicallyRegularAtFor_iff_exists_parabolicSubderiv
    vBar_mem_proximalSubdiff_psi] at hreg
  obtain ⟨zBar, _, heq⟩ := hreg critDirW critDirW_mem_criticalCone
    (by rw [secondSubderiv_psi_critDirW]; exact EReal.coe_ne_top 0)
  rw [secondSubderiv_psi_critDirW] at heq
  exact (ne_of_lt (parabolicSubderiv_psi_add_inner_pos zBar)) heq

/-! ### 9. Main Counterexample Theorem for Proposition 3.2(ii) -/

/-- **Counterexample to strong parabolic regularity in Proposition 3.2(ii)** of Chieu, Trang,
and Tuan (arXiv:2109.03399): the composite function `counterexamplePsi = counterexampleG ∘
counterexampleF` satisfies `IsCompositeRep`, `counterexampleVBar ∈ ∂ψ(0)`, MSQC with constant `0`,
and for every Lagrange multiplier `y ∈ ∂g(0)` with `F* y = v̄` (uniquely `y = ȳ`), `g` is
parabolically epi-differentiable at `0` for every direction in `K_g(0, y)` and strongly
parabolically regular at `(0, y)`, yet `ψ` fails to be strongly parabolically regular at
`(0, v̄)`. -/
theorem proposition_3_2_strong_parabolicRegularity_counterexample :
    IsCompositeRep counterexamplePsi counterexampleG counterexampleF 0 counterexampleF 0 1 ∧
    counterexampleVBar ∈ VariationalAnalysis.innerLimitingSubdiff counterexamplePsi 0 ∧
    SatisfiesMSQCWith counterexamplePsi counterexampleG counterexampleF 0 0 ∧
    (∀ y : EuclideanSpace ℝ (Fin 4),
      y ∈ VariationalAnalysis.innerLimitingSubdiff counterexampleG (counterexampleF 0) →
      counterexampleF.adjoint y = counterexampleVBar →
      (∀ u ∈ VariationalAnalysis.criticalCone counterexampleG (counterexampleF 0) y,
        VariationalAnalysis.IsParabolicallyEpiDiffAtFor counterexampleG (counterexampleF 0) u) ∧
      VariationalAnalysis.IsParabolicallyRegularAtFor counterexampleG (counterexampleF 0) y) ∧
    ¬ VariationalAnalysis.IsParabolicallyRegularAtFor counterexamplePsi 0 counterexampleVBar := by
  refine ⟨counterexample_isCompositeRep, counterexampleVBar_mem_innerLimitingSubdiff,
    counterexample_satisfiesMSQCWith, fun y hy hadj ↦ ?_,
    not_isParabolicallyRegularAtFor_counterexamplePsi⟩
  have hF0 : counterexampleF 0 = 0 := map_zero counterexampleF
  rw [hF0] at hy ⊢
  obtain rfl : y = counterexampleYBar := counterexample_multiplier_unique hy hadj
  exact ⟨fun _ hu ↦ counterexampleG_isParabolicallyEpiDiff hu,
    counterexampleG_isParabolicallyRegular⟩

end Papers.arxiv_2109_03399
