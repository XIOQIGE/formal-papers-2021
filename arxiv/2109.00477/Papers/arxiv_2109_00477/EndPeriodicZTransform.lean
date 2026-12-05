module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Bilateral Z-Transformation, Cauchy Contour Inversion, and 4D Spacetime Bilinear Forms

Formalization of the bilateral Z-transformation and Cauchy contour inversion (``)
from Section 2 of Christopher L Duston, *Metrics on End-Periodic Manifolds as Models for Dark
Matter* (`arXiv:2109.00477v1`):

* **Annular Cauchy--Goursat theorem** (`circleIntegral_eq_of_differentiableOn_closedAnnulus`,
  `circleIntegral_eq_of_differentiableOn_annulus`): contour radius-independence on closed and open
  annuli.
* **Bilateral Z-transformation** (`zTransform`): the Laurent series `∑' n : ℤ, z ^ n • c n` in a
  complex Banach space, annular convergence (`summable_zTransform_of_decay`), complex
  differentiability (`differentiableOn_zTransform`), Cauchy contour inversion
  (`zTransform_inversion`, `zTransform_inversion_div_z`), and contour radius-independence
  (`zTransform_inversion_radius_independent`).
* **Complexified 4D spacetime bilinear forms** (`complexBilinOfMatrix`, `complexifyBilin4`,
  `complexMinkowskiBilin4`, `exampleBilateralSpacetimeMetrics`): specialization to
  `(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ` with concrete bilateral convergence and non-vanishing
  sum witnesses.

## Main declarations

* `Papers.arxiv_2109_00477.circleIntegral_eq_of_differentiableOn_closedAnnulus`,
  `Papers.arxiv_2109_00477.circleIntegral_eq_of_differentiableOn_annulus`
* `Papers.arxiv_2109_00477.zTransform`,
  `Papers.arxiv_2109_00477.summable_zTransform_of_decay`,
  `Papers.arxiv_2109_00477.differentiableOn_zTransform`,
  `Papers.arxiv_2109_00477.zTransform_inversion`,
  `Papers.arxiv_2109_00477.zTransform_inversion_div_z`,
  `Papers.arxiv_2109_00477.zTransform_inversion_radius_independent`
* `Papers.arxiv_2109_00477.complexBilinOfMatrix`,
  `Papers.arxiv_2109_00477.complexifyBilin4`,
  `Papers.arxiv_2109_00477.complexMinkowskiBilin4`,
  `Papers.arxiv_2109_00477.zTransform_bilin4_inversion`,
  `Papers.arxiv_2109_00477.exampleBilateralSpacetimeMetrics`,
  `Papers.arxiv_2109_00477.zTransform_exampleBilateralSpacetimeMetrics_one`

## Source correspondence

Corresponds to Section 2 (``, L68–75, ``) of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_00477

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal Real

/-! ### 1. Cauchy--Goursat Theorem on Annuli -/

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy--Goursat theorem on a closed annulus**: if `f : ℂ → E` is complex differentiable on
`closedBall c R \ ball c r` with `0 < r ≤ R`, then its circle integrals over `C(c, R)` and
`C(c, r)` are equal. -/
theorem circleIntegral_eq_of_differentiableOn_closedAnnulus {c : ℂ} {r R : ℝ}
    (h0 : 0 < r) (hle : r ≤ R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (closedBall c R \ ball c r)) :
    (∮ z in C(c, R), f z) = ∮ z in C(c, r), f z := by
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hle countable_empty
    hf.continuousOn fun z hz ↦ ?_
  have hopen : IsOpen (ball c R \ closedBall c r) := isOpen_ball.sdiff isClosed_closedBall
  have hsub : ball c R \ closedBall c r ⊆ closedBall c R \ ball c r :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  exact (hf.mono hsub).differentiableAt (hopen.mem_nhds hz.1)

/-- **Cauchy--Goursat theorem on an open annulus**: if `f : ℂ → E` is complex differentiable on
`{z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}` with `0 ≤ r₁`, then for any two radii `s₁, s₂ ∈ (r₁, r₂)`,
the circle integrals of `f` over `C(c, s₁)` and `C(c, s₂)` are equal. -/
theorem circleIntegral_eq_of_differentiableOn_annulus {c : ℂ} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hs₁ : r₁ < s₁) (hs₁' : s₁ < r₂) (hs₂ : r₁ < s₂) (hs₂' : s₂ < r₂)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}) :
    (∮ z in C(c, s₁), f z) = ∮ z in C(c, s₂), f z := by
  have hle_case : ∀ {a b : ℝ}, r₁ < a → a ≤ b → b < r₂ →
      (∮ z in C(c, b), f z) = ∮ z in C(c, a), f z := by
    intro a b ha hab hb
    refine circleIntegral_eq_of_differentiableOn_closedAnnulus (hr₁.trans_lt ha) hab
      (hf.mono fun z hz ↦ ?_)
    rw [Set.mem_sdiff, mem_closedBall_iff_norm, mem_ball_iff_norm, not_lt] at hz
    exact ⟨ha.trans_le hz.2, hz.1.trans_lt hb⟩
  rcases le_total s₁ s₂ with hle | hle
  · exact (hle_case hs₁ hle hs₂').symm
  · exact hle_case hs₂ hle hs₁'

end Annulus

/-! ### 2. Bilateral Z-Transformation, Cauchy Contour Inversion, and Radius-Independence -/

section ZTransform

/-- The bilateral **Z-transformation** (Laurent series in the paper's `z ↔ z⁻¹` convention)
of a bilateral sequence `c : ℤ → E` in a complex normed space:
`zTransform c z = ∑' n : ℤ, z ^ n • c n`. -/
noncomputable def zTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℤ → E) (z : ℂ) : E :=
  ∑' n : ℤ, z ^ n • c n

/-- Unfolding lemma for `zTransform`. -/
theorem zTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℤ → E) (z : ℂ) :
    zTransform c z = ∑' n : ℤ, z ^ n • c n := by rfl

@[simp]
theorem zTransform_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ) :
    zTransform (0 : ℤ → E) z = 0 := by simp [zTransform]

@[simp]
theorem zTransform_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℤ) (a : E) (z : ℂ) :
    zTransform (Pi.single n a) z = z ^ n • a := by
  rw [zTransform_def, tsum_eq_single n]
  · simp
  · intro k hk; simp [hk]

/-- Additivity of `zTransform` under pointwise summability. -/
theorem zTransform_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c₁ c₂ : ℤ → E} {z : ℂ}
    (h₁ : Summable fun n : ℤ ↦ z ^ n • c₁ n) (h₂ : Summable fun n : ℤ ↦ z ^ n • c₂ n) :
    zTransform (c₁ + c₂) z = zTransform c₁ z + zTransform c₂ z := by
  simp only [zTransform, Pi.add_apply, smul_add]
  exact h₁.tsum_add h₂

/-- Scalar homogeneity of `zTransform` under pointwise summability. -/
theorem zTransform_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) {c : ℤ → E} {z : ℂ} (h : Summable fun n : ℤ ↦ z ^ n • c n) :
    zTransform (a • c) z = a • zTransform c z := by
  simp only [zTransform, Pi.smul_apply]
  simp_rw [smul_comm _ a]
  exact h.tsum_const_smul a

/-- Under bilateral geometric decay bounds `‖c k‖ ≤ C₁ / r₂ ^ k` and `‖c (-k)‖ ≤ C₂ * r₁ ^ k`
(`0 ≤ r₁`), the series `fun n : ℤ ↦ ‖z ^ n • c n‖` is summable on `{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`.
-/
theorem summable_norm_zTransform_of_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℤ → E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) :
    Summable fun n : ℤ ↦ ‖z ^ n • c n‖ := by
  obtain ⟨C₁, hC₁⟩ := hpos
  obtain ⟨C₂, hC₂⟩ := hneg
  have hz_pos : 0 < ‖z‖ := hr₁.trans_lt hz₁
  have hr₂_pos : 0 < r₂ := hz_pos.trans hz₂
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have hq_nn : 0 ≤ ‖z‖ / r₂ := div_nonneg (norm_nonneg z) hr₂_pos.le
    have hq_lt : ‖z‖ / r₂ < 1 := (div_lt_one hr₂_pos).mpr hz₂
    refine ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left C₁).of_nonneg_of_le
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [zpow_natCast, norm_smul, norm_pow, div_pow, ← mul_div_assoc, mul_comm C₁ (‖z‖ ^ k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC₁ k) (pow_nonneg (norm_nonneg z) k)
  · have hq_nn : 0 ≤ r₁ / ‖z‖ := div_nonneg hr₁ hz_pos.le
    have hq_lt : r₁ / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hz₁
    have hgeom : Summable fun k : ℕ ↦ C₂ * (r₁ / ‖z‖) ^ (k + 1) :=
      ((summable_geometric_of_lt_one hq_nn hq_lt).comp_injective Nat.succ_injective).mul_left C₂
    refine hgeom.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    have hpow : ‖z ^ (-(k + 1 : ℤ))‖ = ‖z‖⁻¹ ^ (k + 1) := by
      rw [norm_zpow, zpow_neg, ← Nat.cast_succ, zpow_natCast, inv_pow]
    rw [norm_smul, hpow, inv_pow, inv_mul_eq_div, div_pow, mul_div_assoc']
    have hk := hC₂ (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hk
    exact div_le_div_of_nonneg_right hk (pow_nonneg (norm_nonneg z) (k + 1))

/-- Under bilateral geometric decay bounds on `(r₁, r₂)` (`0 ≤ r₁`), the bilateral Z-transform
series `fun n : ℤ ↦ z ^ n • c n` is summable at every point `z` of the open annulus
`{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`. -/
theorem summable_zTransform_of_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) :
    Summable fun n : ℤ ↦ z ^ n • c n :=
  (summable_norm_zTransform_of_decay hr₁ hpos hneg hz₁ hz₂).of_norm

/-- Decomposition of `zTransform c z` on the convergence annulus into its nonnegative-power
analytic part and negative-power principal part. -/
theorem zTransform_eq_tsum_nat_add_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) :
    zTransform c z =
      (∑' k : ℕ, z ^ k • c k) + ∑' k : ℕ, z ^ (-(k + 1 : ℕ) : ℤ) • c (-(k + 1)) := by
  have hsum := summable_zTransform_of_decay hr₁ hpos hneg hz₁ hz₂
  have h1 : Summable fun k : ℕ ↦ z ^ (k : ℤ) • c k := hsum.comp_injective Nat.cast_injective
  have h2 : Summable fun k : ℕ ↦ z ^ (-(k + 1 : ℤ)) • c (-(k + 1)) :=
    hsum.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  rw [zTransform_def, tsum_of_nat_of_neg_add_one h1 h2]
  simp [zpow_natCast]

private lemma norm_mkPiRing_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (x : E) :
    ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin k) x‖ ≤ ‖x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg x) fun m ↦ ?_
  rw [ContinuousMultilinearMap.mkPiRing_apply, norm_smul, Complex.norm_prod, mul_comm]

/-- **Complex differentiability of `zTransform` on an open annulus**: under bilateral geometric
decay bounds on `(r₁, r₂)` (`0 ≤ r₁`), `zTransform c` is complex differentiable on
`{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`. -/
theorem differentiableOn_zTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k) :
    DifferentiableOn ℂ (zTransform c) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
  obtain ⟨C₁, hC₁⟩ := hpos
  obtain ⟨C₂, hC₂⟩ := hneg
  have hC₂_nn : 0 ≤ C₂ := by have h0 := hC₂ 0; simpa using (norm_nonneg (c 0)).trans h0
  let pPos : FormalMultilinearSeries ℂ ℂ E :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (c k)
  let pNeg : FormalMultilinearSeries ℂ ℂ E :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (c (-(k + 1)))
  intro z₀ ⟨hz₀_gt, hz₀_lt⟩
  have hz₀_pos : 0 < ‖z₀‖ := hr₁.trans_lt hz₀_gt
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  have hr₂_pos : 0 < r₂ := hz₀_pos.trans hz₀_lt
  let R₂ : ℝ≥0 := ⟨r₂, hr₂_pos.le⟩
  have hradPos : (R₂ : ℝ≥0∞) ≤ pPos.radius := by
    refine pPos.le_radius_of_bound C₁ fun k ↦ ?_
    calc ‖pPos k‖ * (R₂ : ℝ) ^ k
        ≤ ‖c k‖ * r₂ ^ k :=
          mul_le_mul_of_nonneg_right (norm_mkPiRing_le k (c k)) (pow_nonneg hr₂_pos.le k)
      _ ≤ (C₁ / r₂ ^ k) * r₂ ^ k :=
          mul_le_mul_of_nonneg_right (hC₁ k) (pow_nonneg hr₂_pos.le k)
      _ = C₁ := div_mul_cancel₀ C₁ (pow_ne_zero k hr₂_pos.ne')
  have hpPos : HasFPowerSeriesOnBall pPos.sum pPos 0 R₂ :=
    { r_le := hradPos
      r_pos := ENNReal.coe_pos.mpr hr₂_pos
      hasSum := fun {y} hy ↦ by
        rw [Metric.eball_coe, mem_ball_zero_iff] at hy
        have hsum : HasSum (fun n ↦ pPos n fun _ ↦ y) (pPos.sum y) := by
          refine pPos.hasSum ?_
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
          exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖y‖₊ < R₂ from hy)) hradPos
        simpa using hsum }
  have hdiffPos : DifferentiableAt ℂ pPos.sum z₀ :=
    hpPos.differentiableOn.differentiableAt
      (isOpen_eball.mem_nhds (by rw [Metric.eball_coe, mem_ball_zero_iff]; exact hz₀_lt))
  have hs_pos : 0 < (r₁ + ‖z₀‖) / 2 := by linarith
  have hs_gt : r₁ < (r₁ + ‖z₀‖) / 2 := by linarith
  have hs_lt : (r₁ + ‖z₀‖) / 2 < ‖z₀‖ := by linarith
  set s : ℝ := (r₁ + ‖z₀‖) / 2
  let Sinv : ℝ≥0 := ⟨s⁻¹, (inv_pos.mpr hs_pos).le⟩
  have hradNeg : (Sinv : ℝ≥0∞) ≤ pNeg.radius := by
    refine pNeg.le_radius_of_bound (C₂ * s) fun k ↦ ?_
    have hpow_le : r₁ ^ (k + 1) ≤ s ^ (k + 1) := pow_le_pow_left₀ hr₁ hs_gt.le (k + 1)
    have hk := hC₂ (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hk
    calc ‖pNeg k‖ * (Sinv : ℝ) ^ k
        ≤ ‖c (-(k + 1))‖ * (s⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right (norm_mkPiRing_le k _) (pow_nonneg (inv_pos.mpr hs_pos).le k)
      _ ≤ (C₂ * r₁ ^ (k + 1)) * (s⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hk (pow_nonneg (inv_pos.mpr hs_pos).le k)
      _ ≤ (C₂ * s ^ (k + 1)) * (s⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC₂_nn)
            (pow_nonneg (inv_pos.mpr hs_pos).le k)
      _ = C₂ * s := by rw [pow_succ, inv_pow]; field_simp [hs_pos.ne']
  have hpNeg : HasFPowerSeriesOnBall pNeg.sum pNeg 0 Sinv :=
    { r_le := hradNeg
      r_pos := ENNReal.coe_pos.mpr (inv_pos.mpr hs_pos)
      hasSum := fun {y} hy ↦ by
        rw [Metric.eball_coe, mem_ball_zero_iff] at hy
        have hsum : HasSum (fun n ↦ pNeg n fun _ ↦ y) (pNeg.sum y) := by
          refine pNeg.hasSum ?_
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
          exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖y‖₊ < Sinv from hy)) hradNeg
        simpa using hsum }
  have hz₀_inv_mem : z₀⁻¹ ∈ eball (0 : ℂ) Sinv := by
    rw [Metric.eball_coe, mem_ball_zero_iff, norm_inv]
    exact inv_strictAnti₀ hs_pos hs_lt
  have hdiffNeg : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹ • pNeg.sum z⁻¹) z₀ :=
    (differentiableAt_inv hz₀_ne).smul
      ((hpNeg.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hz₀_inv_mem)).comp z₀
        (differentiableAt_inv hz₀_ne))
  let V : Set ℂ := {z : ℂ | s < ‖z‖ ∧ ‖z‖ < r₂}
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_norm
  have hV_nhds : V ∈ 𝓝 z₀ := hV_open.mem_nhds ⟨hs_lt, hz₀_lt⟩
  have hEq : zTransform c =ᶠ[𝓝 z₀] fun z : ℂ ↦ pPos.sum z + z⁻¹ • pNeg.sum z⁻¹ := by
    refine Filter.eventually_of_mem hV_nhds fun z hz ↦ ?_
    have hz₁' : r₁ < ‖z‖ := hs_gt.trans hz.1
    rw [zTransform_eq_tsum_nat_add_neg hr₁ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hz₁' hz.2]
    have hsum := summable_zTransform_of_decay hr₁ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hz₁' hz.2
    have h2 : Summable fun k : ℕ ↦ z ^ (-(k + 1 : ℤ)) • c (-(k + 1)) :=
      hsum.comp_injective fun _ _ h ↦ Int.negSucc.inj h
    have hpPos_eq : pPos.sum z = ∑' k : ℕ, z ^ k • c k := by
      simp [FormalMultilinearSeries.sum, pPos]
    have hpNeg_eq : z⁻¹ • pNeg.sum z⁻¹ =
        ∑' k : ℕ, z ^ (-(k + 1 : ℕ) : ℤ) • c (-(k + 1)) := by
      have hsum_neg : Summable fun k : ℕ ↦ (z⁻¹) ^ k • c (-(k + 1)) := by
        have h' : (fun k : ℕ ↦ (z⁻¹) ^ k • c (-(k + 1))) =
            fun k : ℕ ↦ z • (z ^ (-(k + 1 : ℕ) : ℤ) • c (-(k + 1))) := by
          ext k
          have hz_ne : z ≠ 0 := norm_pos_iff.mp (hs_pos.trans hz.1)
          rw [smul_smul, zpow_neg, zpow_natCast, inv_pow, pow_succ', mul_inv,
            mul_inv_cancel_left₀ hz_ne]
        rw [h']
        exact h2.const_smul z
      simp only [FormalMultilinearSeries.sum, pNeg, ContinuousMultilinearMap.mkPiRing_apply,
        Fin.prod_const]
      rw [← hsum_neg.tsum_const_smul z⁻¹]
      refine tsum_congr fun k ↦ ?_
      rw [smul_smul, zpow_neg, zpow_natCast, inv_pow, pow_succ', mul_inv]
    dsimp only
    rw [hpPos_eq, hpNeg_eq]
  exact (hdiffPos.add hdiffNeg).congr_of_eventuallyEq hEq |>.differentiableWithinAt

/-- **Cauchy contour inversion** (``): for a bilateral sequence `c : ℤ → E`
with geometric decay on `{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` (`0 ≤ r₁`) and any contour radius
`s ∈ (r₁, r₂)`, the `n`-th coefficient is recovered by
`(2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s), z ^ (-n - 1) • zTransform c z = c n`. -/
theorem zTransform_inversion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s), z ^ (-n - 1) • zTransform c z = c n := by
  have hs_pos : 0 < s := hr₁.trans_lt hs₁
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_norm : ‖(s : ℂ)‖ = s := Complex.norm_of_nonneg hs_pos.le
  have hsum_norm : Summable fun k : ℤ ↦ s ^ k * ‖c k‖ := by
    have h := summable_norm_zTransform_of_decay hr₁ hpos hneg
      (z := (s : ℂ)) (by rwa [hs_norm]) (by rwa [hs_norm])
    simpa only [norm_smul, norm_zpow, hs_norm] using h
  let F : ℤ → ℝ → E := fun k θ ↦
    deriv (circleMap 0 s) θ • (circleMap 0 s θ ^ (-n - 1) • (circleMap 0 s θ ^ k • c k))
  let bound : ℤ → ℝ → ℝ := fun k _ ↦ s * (s ^ (-n - 1) * (s ^ k * ‖c k‖))
  have hF_meas : ∀ k : ℤ, AEStronglyMeasurable (F k) (volume.restrict (Ι 0 (2 * π))) := by
    intro k
    have hcm : Continuous (circleMap 0 s) := continuous_circleMap 0 s
    have hne : ∀ θ : ℝ, circleMap 0 s θ ≠ 0 := fun θ ↦ circleMap_ne_center hs_ne
    have hcont : Continuous (F k) := by
      simp only [F, deriv_circleMap]
      exact ((hcm.mul continuous_const).smul
        ((hcm.zpow₀ (-n - 1) fun θ ↦ Or.inl (hne θ)).smul
          ((hcm.zpow₀ k fun θ ↦ Or.inl (hne θ)).smul continuous_const)))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ k : ℤ, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * π) → ‖F k θ‖ ≤ bound k θ := by
    intro k
    refine ae_of_all _ fun θ _ ↦ ?_
    simp only [F, bound, deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero,
      abs_of_pos hs_pos, norm_I, mul_one, norm_zpow, le_refl]
  have bound_summable : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * π) → Summable fun k ↦ bound k θ :=
    ae_of_all _ fun _ _ ↦ (hsum_norm.mul_left _).mul_left _
  have bound_integrable : IntervalIntegrable (fun θ ↦ ∑' k : ℤ, bound k θ) volume 0 (2 * π) := by
    dsimp only [bound]; exact intervalIntegrable_const
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * π) →
      HasSum (fun k ↦ F k θ)
        (deriv (circleMap 0 s) θ •
          (circleMap 0 s θ ^ (-n - 1) • zTransform c (circleMap 0 s θ))) := by
    refine ae_of_all _ fun θ _ ↦ ?_
    have hcirc_norm : ‖circleMap 0 s θ‖ = s := by simp [abs_of_pos hs_pos]
    have hsum_θ := summable_zTransform_of_decay hr₁ hpos hneg
      (z := circleMap 0 s θ) (by rwa [hcirc_norm]) (by rwa [hcirc_norm])
    exact ((hsum_θ.hasSum.const_smul (circleMap 0 s θ ^ (-n - 1))).const_smul
      (deriv (circleMap 0 s) θ))
  have hint_sum : HasSum (fun k : ℤ ↦ ∫ θ in 0..2 * π, F k θ)
      (∮ z in C(0, s), z ^ (-n - 1) • zTransform c z) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound bound_summable
      bound_integrable h_lim
  have hterm : ∀ k : ℤ, (∫ θ in 0..2 * π, F k θ) = if k = n then (2 * π * I : ℂ) • c n else 0 := by
    intro k
    have heq_int : (∫ θ in 0..2 * π, F k θ) =
        ∮ z in C(0, s), z ^ (k - n - 1) • c k := by
      change (∮ z in C(0, s), z ^ (-n - 1) • (z ^ k • c k)) =
        ∮ z in C(0, s), z ^ (k - n - 1) • c k
      refine circleIntegral.integral_congr hs_pos.le fun z hz ↦ ?_
      have hz_ne : z ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hz
        exact norm_pos_iff.mp (hz ▸ hs_pos)
      rw [smul_smul, ← zpow_add₀ hz_ne]
      congr 2; ring
    rw [heq_int, circleIntegral.integral_smul_const]
    split_ifs with hk
    · subst hk
      have hexp : k - k - 1 = (-1 : ℤ) := by ring
      rw [hexp]
      simpa using congrArg (· • c k) (circleIntegral.integral_sub_center_inv 0 hs_ne)
    · have hexp : k - n - 1 ≠ -1 := fun h ↦ hk (by omega)
      have hz_int : (∮ z in C(0, s), z ^ (k - n - 1)) = 0 := by
        simpa using circleIntegral.integral_sub_zpow_of_ne hexp 0 0 s
      rw [hz_int, zero_smul]
  have hint_eq : (∮ z in C(0, s), z ^ (-n - 1) • zTransform c z) = (2 * π * I : ℂ) • c n := by
    have hsingle : HasSum (fun k : ℤ ↦ ∫ θ in 0..2 * π, F k θ) ((2 * π * I : ℂ) • c n) := by
      simp_rw [hterm]
      exact hasSum_ite_eq n ((2 * π * I : ℂ) • c n)
    exact hint_sum.unique hsingle
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [hint_eq, inv_smul_smul₀ h2piI]

/-- **Cauchy contour inversion** in the differential form `z ^ (-n) • (z⁻¹ • zTransform c z)`
matching ``:
`(2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s), z ^ (-n) • (z⁻¹ • zTransform c z) = c n`. -/
theorem zTransform_inversion_div_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s), z ^ (-n) • (z⁻¹ • zTransform c z) = c n := by
  have hs_pos : 0 < s := hr₁.trans_lt hs₁
  have hcongr : (∮ z in C(0, s), z ^ (-n) • (z⁻¹ • zTransform c z)) =
      ∮ z in C(0, s), z ^ (-n - 1) • zTransform c z := by
    refine circleIntegral.integral_congr hs_pos.le fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.mp (hz ▸ hs_pos)
    rw [smul_smul, ← zpow_neg_one, ← zpow_add₀ hz_ne, ← sub_eq_add_neg]
  rw [hcongr]
  exact zTransform_inversion hr₁ hpos hneg hs₁ hs₂ n

/-- **Annulus radius-independence of Cauchy contour inversion**: for any two radii
`s₁, s₂ ∈ (r₁, r₂)`, the contour inversion integrals over `C(0, s₁)` and `C(0, s₂)` coincide by
Cauchy's theorem on the annulus (`circleIntegral_eq_of_differentiableOn_annulus`). -/
theorem zTransform_inversion_radius_independent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℤ → E} {r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s₁) (hs₁' : s₁ < r₂) (hs₂ : r₁ < s₂) (hs₂' : s₂ < r₂) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s₁), z ^ (-n - 1) • zTransform c z =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s₂), z ^ (-n - 1) • zTransform c z := by
  have hdiff_zt := differentiableOn_zTransform hr₁ hpos hneg
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (-n - 1) • zTransform c z)
      {z : ℂ | r₁ < ‖z - 0‖ ∧ ‖z - 0‖ < r₂} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, sub_zero] at hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans_lt hz.1)
    have h1 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ w ^ (-n - 1))
        {w : ℂ | r₁ < ‖w - 0‖ ∧ ‖w - 0‖ < r₂} z :=
      (differentiableAt_zpow.mpr (Or.inl hz_ne)).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℂ (zTransform c)
        {w : ℂ | r₁ < ‖w - 0‖ ∧ ‖w - 0‖ < r₂} z := by
      simpa only [sub_zero] using hdiff_zt z hz
    exact h1.smul h2
  rw [circleIntegral_eq_of_differentiableOn_annulus hr₁ hs₁ hs₁' hs₂ hs₂' hdiff]

end ZTransform

/-! ### 3. Complexified 4D Spacetime Bilinear Forms and Bilateral Witnesses -/

section SpacetimeBilinear

noncomputable section

/-- Continuous `ℂ`-bilinear form on `Fin 4 → ℂ` associated to a `4 × 4` complex matrix `M`. -/
def complexBilinOfMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (M.toBilin' u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun a u ↦ by ext v; simp }

@[simp]
theorem complexBilinOfMatrix_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    complexBilinOfMatrix M u v = ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j := by
  simp [complexBilinOfMatrix, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc]

/-- Complexification of a real continuous bilinear form
`B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ` to `(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ`. -/
def complexifyBilin4 (B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) :
    (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ :=
  complexBilinOfMatrix (Matrix.of fun i j ↦ (B (Pi.single i 1) (Pi.single j 1) : ℂ))

@[simp]
theorem complexifyBilin4_apply (B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) (u v : Fin 4 → ℂ) :
    complexifyBilin4 B u v =
      ∑ i : Fin 4, ∑ j : Fin 4, u i * (B (Pi.single i 1) (Pi.single j 1) : ℂ) * v j := by
  simp [complexifyBilin4]

/-- On real vectors `x, y : Fin 4 → ℝ` embedded into `Fin 4 → ℂ`, `complexifyBilin4 B` agrees
with `(B x y : ℂ)`. -/
theorem complexifyBilin4_real (B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
    (x y : Fin 4 → ℝ) :
    complexifyBilin4 B (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) = (B x y : ℂ) := by
  rw [complexifyBilin4_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [pi_eq_sum_univ' x, pi_eq_sum_univ' y]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complexified 4-dimensional Minkowski spacetime bilinear form
`-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on `Fin 4 → ℂ`. -/
def complexMinkowskiBilin4 : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ :=
  complexBilinOfMatrix (Matrix.diagonal ![-1, 1, 1, 1])

@[simp]
theorem complexMinkowskiBilin4_apply (u v : Fin 4 → ℂ) :
    complexMinkowskiBilin4 u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [complexMinkowskiBilin4, Fin.sum_univ_four]

/-- Non-vanishing of the complexified 4-dimensional Minkowski bilinear form. -/
theorem complexMinkowskiBilin4_ne_zero : complexMinkowskiBilin4 ≠ 0 := by
  intro h
  have h0 := congrArg (fun B ↦ B (Pi.single 0 1) (Pi.single 0 1)) h
  simp at h0

/-- Pointwise evaluation of the Z-transform of a bilateral sequence of complexified 4-dimensional
spacetime bilinear forms. -/
theorem zTransform_bilin4_apply
    {gSeq : ℤ → ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖gSeq k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖gSeq (-k)‖ ≤ C₂ * r₁ ^ k)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) (u v : Fin 4 → ℂ) :
    zTransform gSeq z u v = ∑' n : ℤ, z ^ n * gSeq n u v := by
  have hsum := summable_zTransform_of_decay hr₁ hpos hneg hz₁ hz₂
  let ev : ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ v).comp (ContinuousLinearMap.apply ℂ ((Fin 4 → ℂ) →L[ℂ] ℂ) u)
  change ev (∑' n : ℤ, z ^ n • gSeq n) = ∑' n : ℤ, z ^ n * gSeq n u v
  rw [ev.map_tsum hsum]
  simp [ev]

/-- Cauchy contour inversion for a bilateral sequence of complexified 4-dimensional spacetime
bilinear forms `(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ`. -/
theorem zTransform_bilin4_inversion
    {gSeq : ℤ → ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ)} {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖gSeq k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖gSeq (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s), z ^ (-n - 1) • zTransform gSeq z = gSeq n :=
  zTransform_inversion hr₁ hpos hneg hs₁ hs₂ n

/-- Annulus radius-independence for the Z-transform inversion of complexified 4-dimensional
spacetime bilinear forms. -/
theorem zTransform_bilin4_inversion_radius_independent
    {gSeq : ℤ → ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ)} {r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖gSeq k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖gSeq (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s₁) (hs₁' : s₁ < r₂) (hs₂ : r₁ < s₂) (hs₂' : s₂ < r₂) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s₁), z ^ (-n - 1) • zTransform gSeq z =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, s₂), z ^ (-n - 1) • zTransform gSeq z :=
  zTransform_inversion_radius_independent hr₁ hpos hneg hs₁ hs₁' hs₂ hs₂' n

/-- Bilateral scalar sequence `2 ^ (-n)` for `n ≥ 0` and `3 ^ n` for `n < 0`, converging on the
annulus `{z : ℂ | (1 / 3 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}`. -/
def bilateralGeomCoeff (n : ℤ) : ℂ :=
  if 0 ≤ n then (2 : ℂ) ^ (-n) else (3 : ℂ) ^ n

/-- Concrete bilateral sequence of complexified 4-dimensional spacetime bilinear forms
`exampleBilateralSpacetimeMetrics n = bilateralGeomCoeff n • complexMinkowskiBilin4`,
with every mode `n : ℤ` nonzero and converging bilaterally on `1 / 3 < ‖z‖ < 2`. -/
def exampleBilateralSpacetimeMetrics (n : ℤ) :
    (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ :=
  bilateralGeomCoeff n • complexMinkowskiBilin4

/-- Every Fourier/Laurent mode `exampleBilateralSpacetimeMetrics n` (`n : ℤ`) is nonzero. -/
theorem exampleBilateralSpacetimeMetrics_ne_zero (n : ℤ) :
    exampleBilateralSpacetimeMetrics n ≠ 0 := by
  refine smul_ne_zero ?_ complexMinkowskiBilin4_ne_zero
  dsimp [bilateralGeomCoeff]
  split_ifs <;> exact zpow_ne_zero _ (by norm_num)

private lemma exampleBilateralSpacetimeMetrics_decay_pos :
    ∃ C₁ : ℝ, ∀ k : ℕ, ‖exampleBilateralSpacetimeMetrics k‖ ≤ C₁ / (2 : ℝ) ^ k := by
  refine ⟨‖complexMinkowskiBilin4‖, fun k ↦ ?_⟩
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  simp only [exampleBilateralSpacetimeMetrics, bilateralGeomCoeff, hk, ↓reduceIte,
    norm_smul, zpow_neg, zpow_natCast, div_eq_mul_inv]
  norm_num
  exact le_of_eq (mul_comm ((2 ^ k)⁻¹ : ℝ) ‖complexMinkowskiBilin4‖)

private lemma exampleBilateralSpacetimeMetrics_decay_neg :
    ∃ C₂ : ℝ, ∀ k : ℕ, ‖exampleBilateralSpacetimeMetrics (-k)‖ ≤ C₂ * (1 / 3 : ℝ) ^ k := by
  refine ⟨‖complexMinkowskiBilin4‖, fun k ↦ ?_⟩
  cases k with
  | zero => simp [exampleBilateralSpacetimeMetrics, bilateralGeomCoeff]
  | succ m =>
    have hneg : -(m + 1 : ℤ) < 0 := by omega
    simp only [exampleBilateralSpacetimeMetrics, bilateralGeomCoeff, Nat.cast_add, Nat.cast_one,
      not_le.mpr hneg, ↓reduceIte, norm_smul, norm_zpow]
    have h3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
    rw [h3, zpow_neg, ← Nat.cast_succ, zpow_natCast, one_div, inv_pow, mul_comm]

/-- Holomorphicity witness: `zTransform exampleBilateralSpacetimeMetrics` is complex
differentiable on the open annulus `{z : ℂ | (1 / 3 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}`. -/
theorem differentiableOn_exampleBilateralSpacetimeMetrics :
    DifferentiableOn ℂ (zTransform exampleBilateralSpacetimeMetrics)
      {z : ℂ | (1 / 3 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} :=
  differentiableOn_zTransform (by norm_num) exampleBilateralSpacetimeMetrics_decay_pos
    exampleBilateralSpacetimeMetrics_decay_neg

/-- Cauchy contour inversion witness on `exampleBilateralSpacetimeMetrics` for any `s ∈ (1/3, 2)`
and every `n : ℤ`. -/
theorem exampleBilateralSpacetimeMetrics_inversion {s : ℝ} (hs₁ : (1 / 3 : ℝ) < s) (hs₂ : s < 2)
    (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ •
        ∮ z in C(0, s), z ^ (-n - 1) • zTransform exampleBilateralSpacetimeMetrics z =
      exampleBilateralSpacetimeMetrics n :=
  zTransform_bilin4_inversion (by norm_num) exampleBilateralSpacetimeMetrics_decay_pos
    exampleBilateralSpacetimeMetrics_decay_neg hs₁ hs₂ n

/-- Annulus radius-independence witness comparing contour integrals at `s₁ = 1 / 2` and
`s₂ = 3 / 2`. -/
theorem exampleBilateralSpacetimeMetrics_radius_independent (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ •
        ∮ z in C(0, (1 / 2 : ℝ)), z ^ (-n - 1) • zTransform exampleBilateralSpacetimeMetrics z =
      (2 * π * I : ℂ)⁻¹ •
        ∮ z in C(0, (3 / 2 : ℝ)), z ^ (-n - 1) • zTransform exampleBilateralSpacetimeMetrics z :=
  zTransform_bilin4_inversion_radius_independent (by norm_num)
    exampleBilateralSpacetimeMetrics_decay_pos exampleBilateralSpacetimeMetrics_decay_neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

/-- Explicit non-vanishing sum witness at `z = 1`:
`zTransform exampleBilateralSpacetimeMetrics 1 = (5 / 2 : ℂ) • complexMinkowskiBilin4 ≠ 0`. -/
theorem zTransform_exampleBilateralSpacetimeMetrics_one :
    zTransform exampleBilateralSpacetimeMetrics 1 = (5 / 2 : ℂ) • complexMinkowskiBilin4 ∧
      zTransform exampleBilateralSpacetimeMetrics 1 ≠ 0 := by
  have hsum := summable_zTransform_of_decay (by norm_num)
    exampleBilateralSpacetimeMetrics_decay_pos exampleBilateralSpacetimeMetrics_decay_neg
    (z := (1 : ℂ)) (by norm_num) (by norm_num)
  have h1 : Summable fun k : ℕ ↦ (1 : ℂ) ^ (k : ℤ) • exampleBilateralSpacetimeMetrics k :=
    hsum.comp_injective Nat.cast_injective
  have h2 : Summable fun k : ℕ ↦
      (1 : ℂ) ^ (-(k + 1 : ℤ)) • exampleBilateralSpacetimeMetrics (-(k + 1)) :=
    hsum.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  have hpos_sum : (∑' k : ℕ, (1 : ℂ) ^ (k : ℤ) • exampleBilateralSpacetimeMetrics k) =
      (2 : ℂ) • complexMinkowskiBilin4 := by
    have hgeom : HasSum (fun k : ℕ ↦ ((1 / 2 : ℂ) ^ k) • complexMinkowskiBilin4)
        ((1 - (1 / 2 : ℂ))⁻¹ • complexMinkowskiBilin4) :=
      (hasSum_geometric_of_norm_lt_one (by norm_num)).smul_const complexMinkowskiBilin4
    have heq : (fun k : ℕ ↦ (1 : ℂ) ^ (k : ℤ) • exampleBilateralSpacetimeMetrics k) =
        fun k : ℕ ↦ ((1 / 2 : ℂ) ^ k) • complexMinkowskiBilin4 := by
      ext k
      simp [exampleBilateralSpacetimeMetrics, bilateralGeomCoeff, zpow_neg, zpow_natCast]
    rw [heq, hgeom.tsum_eq]
    norm_num
  have hneg_sum : (∑' k : ℕ, (1 : ℂ) ^ (-(k + 1 : ℤ)) •
      exampleBilateralSpacetimeMetrics (-(k + 1))) = (1 / 2 : ℂ) • complexMinkowskiBilin4 := by
    have hgeom : HasSum (fun k : ℕ ↦ ((1 / 3 : ℂ) * (1 / 3 : ℂ) ^ k) • complexMinkowskiBilin4)
        (((1 / 3 : ℂ) * (1 - (1 / 3 : ℂ))⁻¹) • complexMinkowskiBilin4) :=
      ((hasSum_geometric_of_norm_lt_one (by norm_num)).mul_left (1 / 3 : ℂ)).smul_const
        complexMinkowskiBilin4
    have heq : (fun k : ℕ ↦ (1 : ℂ) ^ (-(k + 1 : ℤ)) •
        exampleBilateralSpacetimeMetrics (-(k + 1))) =
        fun k : ℕ ↦ ((1 / 3 : ℂ) * (1 / 3 : ℂ) ^ k) • complexMinkowskiBilin4 := by
      ext k
      have hnot : ¬ ((0 : ℤ) ≤ -(k + 1 : ℤ)) := by omega
      have hexp : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [exampleBilateralSpacetimeMetrics, bilateralGeomCoeff,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hexp]
      simp only [one_pow, zpow_neg, zpow_natCast, pow_succ', mul_inv, mul_one, inv_one, one_smul,
        one_div, inv_pow]
    rw [heq, hgeom.tsum_eq]
    norm_num
  have hval : zTransform exampleBilateralSpacetimeMetrics 1 =
      (5 / 2 : ℂ) • complexMinkowskiBilin4 := by
    rw [zTransform_def, tsum_of_nat_of_neg_add_one h1 h2, hpos_sum, hneg_sum, ← add_smul]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  exact smul_ne_zero (by norm_num) complexMinkowskiBilin4_ne_zero

end

end SpacetimeBilinear

end Papers.arxiv_2109_00477
