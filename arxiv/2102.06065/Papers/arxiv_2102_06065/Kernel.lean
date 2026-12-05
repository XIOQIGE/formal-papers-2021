module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Kernel and Nonlocal Advection Infrastructure

This module formalizes the standing chemotaxis kernel assumptions, the scaled kernel `K_σ`, the
nonlocal advection field `v = χ (K_σ * u)`, the Radon–Stieltjes measure `dK_σ` on `(0, ∞)`, the
exact derivative representation for `v_x`, sharp convolution bounds, stability and dominated
convergence lemmas, and the concrete Keller–Segel kernel witness.

## Main declarations

- `kernelAntideriv`: the tail antiderivative `K̄(x) = -∫_x^∞ K(y) dy`.
- `IsAdmissibleKernel`: standing kernel assumptions from arXiv:2102.06065.
- `scaledKernel`: the rescaled kernel `K_σ(x) = σ⁻¹ K(x / σ)`.
- `advection`: the nonlocal advection field `v(x) = χ ∫ K_σ(y) u(x - y) dy`.
- `kernelStieltjes`, `kernelMeasure`: the right-continuous monotone
  extension of `K_σ` on `(0, ∞)` and its positive finite Borel–Stieltjes measure `dK_σ`.
- `advectionDeriv`: the derivative formula
  `v_x(x) = -(χ / σ) u(x) + χ ∫_{(0, ∞)} (u(x - y) + u(x + y)) dK_σ(y)`.
- `hasDerivAt_advection`, `contDiff_one_advection`: exact
  differentiability and `C^1` regularity of `v` for continuous bounded `u`.
- `abs_advection_le`, `abs_advectionDeriv_le`: sharp `L^∞` bounds
  on `v` and `v_x` for nonnegative bounded continuous `u`.
- `kellerSegelKernel`, `isAdmissibleKernel_kellerSegelKernel`:
  the Keller–Segel exponential kernel `K(x) = -(sign x / 2) e^{-|x|}` and its admissibility proof.

## Source correspondence

- Standing kernel assumptions (`e:K_normalization`, `e:K_antiderivative`):
  `IsAdmissibleKernel`, `kernelAntideriv`.
- Advection and rescaled kernel (`e:advection`): `scaledKernel`, `advection`.
- Exact derivative formula (`e:v_x`): `kernelMeasure`, `advectionDeriv`, `hasDerivAt_advection`.
- Convolution bounds (`l:convolution_bounds`): `abs_advection_le`, `abs_advectionDeriv_le`.
- Keller–Segel kernel example (`r:K`(i)): `kellerSegelKernel`,
  `isAdmissibleKernel_kellerSegelKernel`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-! ### Kernel antiderivative and admissibility assumptions -/

/-- The tail antiderivative `K̄(x) = -∫_x^∞ K(y) dy` of a chemotaxis kernel `K`. -/
noncomputable def kernelAntideriv (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(∫ y in Set.Ioi x, K y)

lemma kernelAntideriv_def (K : ℝ → ℝ) (x : ℝ) :
    kernelAntideriv K x = -(∫ y in Set.Ioi x, K y) := rfl

/-- Standing admissibility assumptions on the chemotaxis kernel `K : ℝ → ℝ` from
arXiv:2102.06065 (`e:K_normalization`, `e:K_antiderivative`): `K` is integrable, bounded, odd,
monotone increasing on `(-∞, 0)` and `(0, ∞)`, nonpositive on `(0, ∞)`, normalized so that
`‖K‖_{L¹} = 1` and `K(0⁺) = -1/2`, and its tail antiderivative `K̄` satisfies
`(1 + |x|) K̄(x) ∈ L¹(ℝ)`. -/
def IsAdmissibleKernel (K : ℝ → ℝ) : Prop :=
  MeasureTheory.Integrable K volume ∧ (∃ M, ∀ x, |K x| ≤ M) ∧ (∀ x, K (-x) = -K x) ∧
  MonotoneOn K (Set.Iio 0) ∧ MonotoneOn K (Set.Ioi 0) ∧ (∀ x > 0, K x ≤ 0) ∧
  (∫ x, |K x| = 1) ∧ Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) ∧
  MeasureTheory.Integrable (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv K x) volume

lemma isAdmissibleKernel_def (K : ℝ → ℝ) :
    IsAdmissibleKernel K =
      (MeasureTheory.Integrable K volume ∧ (∃ M, ∀ x, |K x| ≤ M) ∧ (∀ x, K (-x) = -K x) ∧
        MonotoneOn K (Set.Iio 0) ∧ MonotoneOn K (Set.Ioi 0) ∧ (∀ x > 0, K x ≤ 0) ∧
        (∫ x, |K x| = 1) ∧ Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) ∧
        MeasureTheory.Integrable (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv K x) volume) := rfl

lemma isAdmissibleKernel_iff (K : ℝ → ℝ) :
    IsAdmissibleKernel K ↔
      MeasureTheory.Integrable K volume ∧ (∃ M, ∀ x, |K x| ≤ M) ∧ (∀ x, K (-x) = -K x) ∧
      MonotoneOn K (Set.Iio 0) ∧ MonotoneOn K (Set.Ioi 0) ∧ (∀ x > 0, K x ≤ 0) ∧
      (∫ x, |K x| = 1) ∧ Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) ∧
      MeasureTheory.Integrable (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv K x) volume := Iff.rfl

private lemma integral_Iic_eq_integral_Ioi_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) :
    ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← show ∫ x in Set.Ioi (0 : ℝ), f (-x) = ∫ x in Set.Iic (0 : ℝ), f x by
    simp [integral_comp_neg_Ioi]]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf x

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x = 0 := by
  have h := integral_neg_eq_self f volume
  have h' : ∫ x, f (-x) = -(∫ x, f x) := by simp_rw [hodd]; exact integral_neg f
  linarith

private lemma kernelAntideriv_neg_of_odd {f : ℝ → ℝ} (hint : Integrable f volume)
    (hodd : ∀ x, f (-x) = -f x) (x : ℝ) : kernelAntideriv f (-x) = kernelAntideriv f x := by
  have hsplit : (∫ y in Set.Iic (-x), f y) + (∫ y in Set.Ioi (-x), f y) = 0 := by
    simpa [compl_Iic, integral_odd_eq_zero hodd] using integral_add_compl measurableSet_Iic hint
  have hcomp : ∫ y in Set.Ioi x, f (-y) = ∫ y in Set.Iic (-x), f y := integral_comp_neg_Ioi x f
  have hneg : ∫ y in Set.Ioi x, f (-y) = -(∫ y in Set.Ioi x, f y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hodd y, integral_neg]
  rw [kernelAntideriv_def, kernelAntideriv_def]; linarith

namespace IsAdmissibleKernel

variable {K : ℝ → ℝ}

lemma integrable (hK : IsAdmissibleKernel K) : MeasureTheory.Integrable K volume := hK.1
lemma bounded (hK : IsAdmissibleKernel K) : ∃ M, ∀ x, |K x| ≤ M := hK.2.1
lemma odd (hK : IsAdmissibleKernel K) (x : ℝ) : K (-x) = -K x := hK.2.2.1 x
lemma monotoneOn_Iio (hK : IsAdmissibleKernel K) : MonotoneOn K (Set.Iio 0) := hK.2.2.2.1
lemma monotoneOn_Ioi (hK : IsAdmissibleKernel K) : MonotoneOn K (Set.Ioi 0) := hK.2.2.2.2.1
lemma nonpos_of_pos (hK : IsAdmissibleKernel K) {x : ℝ} (hx : 0 < x) : K x ≤ 0 :=
  hK.2.2.2.2.2.1 x hx
lemma integral_abs (hK : IsAdmissibleKernel K) : ∫ x, |K x| = 1 := hK.2.2.2.2.2.2.1
lemma tendsto_right_zero (hK : IsAdmissibleKernel K) :
    Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) := hK.2.2.2.2.2.2.2.1
lemma integrable_weight_antideriv (hK : IsAdmissibleKernel K) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (1 + |x|) * kernelAntideriv K x) volume :=
  hK.2.2.2.2.2.2.2.2

/-- An admissible kernel vanishes at the origin by oddness. -/
lemma map_zero (hK : IsAdmissibleKernel K) : K 0 = 0 := by
  have h := hK.odd 0; rw [neg_zero] at h; linarith

/-- An admissible kernel is nonnegative on `(-∞, 0)`. -/
lemma nonneg_of_neg (hK : IsAdmissibleKernel K) {x : ℝ} (hx : x < 0) : 0 ≤ K x := by
  have h1 : K (-x) ≤ 0 := hK.nonpos_of_pos (neg_pos.mpr hx); rw [hK.odd] at h1; linarith

/-- On `(0, ∞)`, an admissible kernel is bounded below by its right limit `-1/2`. -/
lemma neg_half_le_of_pos (hK : IsAdmissibleKernel K) {x : ℝ} (hx : 0 < x) : -(1 / 2) ≤ K x := by
  refine le_of_tendsto hK.tendsto_right_zero ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact hK.monotoneOn_Ioi hy.1 hx hy.2.le

/-- Every admissible kernel satisfies `|K(x)| ≤ 1/2` for all `x ∈ ℝ`. -/
lemma abs_le_half (hK : IsAdmissibleKernel K) (x : ℝ) : |K x| ≤ 1 / 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 := hK.neg_half_le_of_pos (neg_pos.mpr hx)
    have h2 := hK.nonpos_of_pos (neg_pos.mpr hx)
    rw [hK.odd] at h1 h2; rw [abs_of_nonneg (by linarith)]; linarith
  · rw [hK.map_zero, abs_zero]; norm_num
  · have h1 := hK.neg_half_le_of_pos hx; have h2 := hK.nonpos_of_pos hx
    rw [abs_of_nonpos h2]; linarith

/-- Half-line `L¹` normalization: `∫_{(0, ∞)} |K(x)| dx = 1/2`. -/
lemma integral_abs_Ioi (hK : IsAdmissibleKernel K) : ∫ x in Set.Ioi 0, |K x| = 1 / 2 := by
  have hsplit : (∫ x in Set.Iic (0 : ℝ), |K x|) + (∫ x in Set.Ioi (0 : ℝ), |K x|) = ∫ x, |K x| := by
    simpa [compl_Iic] using integral_add_compl measurableSet_Iic hK.integrable.abs
  rw [integral_Iic_eq_integral_Ioi_of_even (fun x ↦ by rw [hK.odd, abs_neg]),
    hK.integral_abs] at hsplit; linarith

/-- For `x ≥ 0`, the tail antiderivative equals `∫_{(x, ∞)} |K(y)| dy`. -/
lemma kernelAntideriv_eq_integral_abs (hK : IsAdmissibleKernel K) {x : ℝ} (hx : 0 ≤ x) :
    kernelAntideriv K x = ∫ y in Set.Ioi x, |K y| := by
  rw [kernelAntideriv_def, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
    (abs_of_nonpos (hK.nonpos_of_pos (hx.trans_lt hy))).symm

/-- At the origin, `K̄(0) = 1/2`. -/
lemma kernelAntideriv_zero (hK : IsAdmissibleKernel K) : kernelAntideriv K 0 = 1 / 2 := by
  rw [hK.kernelAntideriv_eq_integral_abs le_rfl, hK.integral_abs_Ioi]

/-- `K̄(x) = K̄(0) + ∫_0^x K(y) dy` for all `x ∈ ℝ`. -/
lemma kernelAntideriv_eq_zero_add_intervalIntegral (hK : IsAdmissibleKernel K) (x : ℝ) :
    kernelAntideriv K x = kernelAntideriv K 0 + ∫ y in (0 : ℝ)..x, K y := by
  rw [kernelAntideriv_def, kernelAntideriv_def]
  rcases le_total 0 x with hx | hx
  · have hadd := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x))
      measurableSet_Ioi hK.integrable.integrableOn hK.integrable.integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hx] at hadd; rw [intervalIntegral.integral_of_le hx]; linarith
  · have hadd := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := x) (b := (0 : ℝ)))
      measurableSet_Ioi hK.integrable.integrableOn hK.integrable.integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hx] at hadd; rw [intervalIntegral.integral_of_ge hx]; linarith

/-- The tail antiderivative `K̄` is continuous on `ℝ`. -/
lemma continuous_kernelAntideriv (hK : IsAdmissibleKernel K) : Continuous (kernelAntideriv K) :=
  (continuous_const.add <|
    intervalIntegral.continuous_primitive (fun _ _ ↦ hK.integrable.intervalIntegrable) 0).congr
      fun x ↦ (hK.kernelAntideriv_eq_zero_add_intervalIntegral x).symm

/-- The tail antiderivative `K̄` is even: `K̄(-x) = K̄(x)`. -/
lemma kernelAntideriv_neg (hK : IsAdmissibleKernel K) (x : ℝ) :
    kernelAntideriv K (-x) = kernelAntideriv K x :=
  kernelAntideriv_neg_of_odd hK.integrable hK.odd x

/-- The tail antiderivative `K̄` is nonnegative everywhere. -/
lemma kernelAntideriv_nonneg (hK : IsAdmissibleKernel K) (x : ℝ) : 0 ≤ kernelAntideriv K x := by
  rcases le_total 0 x with hx | hx
  · rw [hK.kernelAntideriv_eq_integral_abs hx]
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  · rw [← hK.kernelAntideriv_neg, hK.kernelAntideriv_eq_integral_abs (neg_nonneg.mpr hx)]
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _

/-- The tail antiderivative `K̄` is antitone on `[0, ∞)`. -/
lemma antitoneOn_kernelAntideriv (hK : IsAdmissibleKernel K) :
    AntitoneOn (kernelAntideriv K) (Set.Ici 0) := fun _ hx _ hy hxy ↦ by
  rw [hK.kernelAntideriv_eq_integral_abs hx, hK.kernelAntideriv_eq_integral_abs hy]
  exact setIntegral_mono_set hK.integrable.abs.integrableOn
    (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (Set.Ioi_subset_Ioi hxy))

/-- The tail antiderivative vanishes at `+∞`: `K̄(x) → 0` as `x → +∞`. -/
lemma tendsto_kernelAntideriv_atTop (hK : IsAdmissibleKernel K) :
    Filter.Tendsto (kernelAntideriv K) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ ∫ y, (Set.Ioi x).indicator K y) Filter.atTop
      (nhds (∫ _ : ℝ, (0 : ℝ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y ↦ |K y|)
      (Eventually.of_forall fun _ ↦ hK.integrable.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; by_cases hy : y ∈ Set.Ioi x <;> simp [hy])
      hK.integrable.abs
      (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop y] with x hx
        simp [Set.mem_Ioi, not_lt.mpr hx])
  simp only [integral_zero] at h0
  simpa only [neg_zero] using h0.neg.congr fun x ↦ by
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, ← kernelAntideriv_def]

/-- An admissible kernel vanishes at `+∞`: `K(x) → 0` as `x → +∞`. -/
lemma tendsto_atTop (hK : IsAdmissibleKernel K) : Filter.Tendsto K Filter.atTop (nhds 0) := by
  have hbdd : BddAbove (K '' Set.Ioi 0) := ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hK.nonpos_of_pos hy⟩
  have hne : (K '' Set.Ioi 0).Nonempty := ⟨K 1, 1, zero_lt_one, rfl⟩
  set L : ℝ := sSup (K '' Set.Ioi 0)
  have hL_le : L ≤ 0 := csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact hK.nonpos_of_pos hy)
  have hL_zero : L = 0 := by
    by_contra hne0
    have hL_lt : L < 0 := lt_of_le_of_ne hL_le hne0
    set R : ℝ := 2 / (-L)
    have hR : 0 < R := div_pos two_pos (neg_pos.mpr hL_lt)
    have h1 : (-L) * R ≤ ∫ x in Set.Ioc 0 R, |K x| := by
      rw [← show ∫ _ in Set.Ioc 0 R, (-L) = (-L) * R by simp [hR.le, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        hK.integrable.abs.integrableOn measurableSet_Ioc fun x hx ↦ ?_
      rw [abs_of_nonpos (hK.nonpos_of_pos hx.1)]; linarith [le_csSup hbdd ⟨x, hx.1, rfl⟩]
    have h2 : ∫ x in Set.Ioc 0 R, |K x| ≤ 1 :=
      hK.integral_abs ▸ setIntegral_le_integral hK.integrable.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    have h3 : (-L) * R = 2 := by dsimp [R]; field_simp [ne_of_gt (neg_pos.mpr hL_lt)]
    linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hKx₀⟩ := exists_lt_of_lt_csSup hne (show -ε < L by linarith)
  refine ⟨x₀, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (hK.nonpos_of_pos (hx₀.trans_le hx))]
  linarith [hKx₀.trans_le (hK.monotoneOn_Ioi hx₀ (hx₀.trans_le hx) hx)]

end IsAdmissibleKernel

/-! ### Rescaled kernel `K_σ` -/

/-- The rescaled chemotaxis kernel `K_σ(x) = σ⁻¹ K(x / σ)`. -/
noncomputable def scaledKernel (K : ℝ → ℝ) (σ x : ℝ) : ℝ :=
  σ⁻¹ * K (x / σ)

lemma scaledKernel_def (K : ℝ → ℝ) (σ : ℝ) :
    scaledKernel K σ = fun x ↦ σ⁻¹ * K (x / σ) := rfl

lemma scaledKernel_apply (K : ℝ → ℝ) (σ x : ℝ) :
    scaledKernel K σ x = σ⁻¹ * K (x / σ) := rfl

section ScaledKernel

variable {K : ℝ → ℝ} {σ : ℝ}

/-- Oddness of `K_σ`. -/
lemma scaledKernel_neg (hK : IsAdmissibleKernel K) (σ x : ℝ) :
    scaledKernel K σ (-x) = -scaledKernel K σ x := by
  simp only [scaledKernel_apply, neg_div, hK.odd, mul_neg]

/-- Monotonicity of `K_σ` on `(0, ∞)` for `σ > 0`. -/
lemma monotoneOn_scaledKernel_Ioi (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    MonotoneOn (scaledKernel K σ) (Set.Ioi 0) := fun _ hx _ hy hxy ↦
  mul_le_mul_of_nonneg_left
    (hK.monotoneOn_Ioi (div_pos hx hσ) (div_pos hy hσ) (div_le_div_of_nonneg_right hxy hσ.le))
    (inv_nonneg.mpr hσ.le)

/-- Nonpositivity of `K_σ` on `(0, ∞)` for `σ > 0`. -/
lemma scaledKernel_nonpos_of_pos (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {x : ℝ} (hx : 0 < x) : scaledKernel K σ x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσ.le) (hK.nonpos_of_pos (div_pos hx hσ))

/-- Lower bound `-(1 / (2σ)) ≤ K_σ(x)` on `(0, ∞)` for `σ > 0`. -/
lemma neg_inv_two_mul_le_scaledKernel (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {x : ℝ} (hx : 0 < x) : -(1 / (2 * σ)) ≤ scaledKernel K σ x := by
  have h := mul_le_mul_of_nonneg_left (hK.neg_half_le_of_pos (div_pos hx hσ)) (inv_nonneg.mpr hσ.le)
  have heq : σ⁻¹ * -(1 / 2) = -(1 / (2 * σ)) := by ring
  simpa only [scaledKernel_apply, heq] using h

/-- Uniform pointwise bound `|K_σ(x)| ≤ 1 / (2σ)` for `σ > 0`. -/
lemma abs_scaledKernel_le (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (x : ℝ) :
    |scaledKernel K σ x| ≤ 1 / (2 * σ) := by
  rw [scaledKernel_apply, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
  calc σ⁻¹ * |K (x / σ)| ≤ σ⁻¹ * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hK.abs_le_half (x / σ)) (inv_nonneg.mpr hσ.le)
    _ = 1 / (2 * σ) := by ring

/-- Integrability of `K_σ` on `ℝ` for `σ > 0`. -/
lemma integrable_scaledKernel (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    MeasureTheory.Integrable (scaledKernel K σ) volume :=
  (hK.integrable.comp_div hσ.ne').const_mul σ⁻¹

/-- Full-line `L¹` normalization of `K_σ`: `∫ |K_σ(x)| dx = 1` for `σ > 0`. -/
lemma integral_abs_scaledKernel (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    ∫ x, |scaledKernel K σ x| = 1 := by
  simp_rw [scaledKernel_apply, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
  rw [integral_const_mul, Measure.integral_comp_div (fun u ↦ |K u|) σ,
    smul_eq_mul, abs_of_pos hσ, hK.integral_abs, mul_one, inv_mul_cancel₀ hσ.ne']

/-- Tail `L¹` integral of `K_σ`: `∫_{(xσ, ∞)} |K_σ(y)| dy = K̄(x)` for `σ > 0` and `x ≥ 0`. -/
lemma integral_abs_scaledKernel_Ioi_mul (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Set.Ioi (x * σ), |scaledKernel K σ y| = kernelAntideriv K x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hind : ∀ y, (Set.Ioi (x * σ)).indicator (fun y ↦ |scaledKernel K σ y|) y =
      σ⁻¹ * (Set.Ioi x).indicator (fun u ↦ |K u|) (y / σ) := fun y ↦ by
    by_cases hy : x * σ < y
    · simp [Set.mem_Ioi, hy, (lt_div_iff₀ hσ).mpr hy, scaledKernel_apply, abs_mul,
        abs_of_pos (inv_pos.mpr hσ)]
    · have hy' : ¬ x < y / σ := fun h ↦ hy ((lt_div_iff₀ hσ).mp h)
      simp [Set.mem_Ioi, hy, hy']
  simp_rw [hind]
  rw [integral_const_mul, Measure.integral_comp_div _ σ, smul_eq_mul, abs_of_pos hσ,
    ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul,
    MeasureTheory.integral_indicator measurableSet_Ioi, hK.kernelAntideriv_eq_integral_abs hx]

/-- Half-line `L¹` normalization of `K_σ`: `∫_{(0, ∞)} |K_σ(x)| dx = 1/2` for `σ > 0`. -/
lemma integral_abs_scaledKernel_Ioi (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    ∫ x in Set.Ioi 0, |scaledKernel K σ x| = 1 / 2 := by
  simpa [zero_mul, hK.kernelAntideriv_zero] using
    integral_abs_scaledKernel_Ioi_mul hK hσ (x := 0) le_rfl

/-- Right limit of `K_σ` at the origin: `K_σ(0⁺) = -1 / (2σ)`. -/
lemma tendsto_scaledKernel_right_zero (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    Filter.Tendsto (scaledKernel K σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * σ)))) := by
  have hdiv0 : Filter.Tendsto (fun x : ℝ ↦ x / σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_div] using
      ((continuous_id.div_const σ).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ x / σ) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv0
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact div_pos hx hσ)
  have heq : σ⁻¹ * -(1 / 2) = -(1 / (2 * σ)) := by ring
  simpa only [Function.comp_def, scaledKernel_def, heq] using
    (hK.tendsto_right_zero.comp hdiv).const_mul σ⁻¹

/-- `K_σ(x) → 0` as `x → +∞` for `σ > 0`. -/
lemma tendsto_scaledKernel_atTop (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    Filter.Tendsto (scaledKernel K σ) Filter.atTop (nhds 0) := by
  simpa only [Function.comp_def, id_eq, scaledKernel_def, mul_zero] using
    (hK.tendsto_atTop.comp (Filter.Tendsto.atTop_div_const hσ tendsto_id)).const_mul σ⁻¹

end ScaledKernel

/-! ### Nonlocal advection `v = χ (K_σ * u)` -/

/-- The nonlocal advection field `v(x) = χ (K_σ * u)(x) = χ ∫ K_σ(y) u(x - y) dy`. -/
noncomputable def advection (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ * ∫ y, scaledKernel K σ y * u (x - y)

lemma advection_def (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) :
    advection K χ σ u = fun x ↦ χ * ∫ y, scaledKernel K σ y * u (x - y) := rfl

lemma advection_apply (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    advection K χ σ u x = χ * ∫ y, scaledKernel K σ y * u (x - y) := rfl

private lemma integrable_scaledKernel_mul_sub {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ : ℝ}
    (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ} (hM : ∀ y, |u y| ≤ M) (x : ℝ) :
    Integrable (fun y ↦ scaledKernel K σ y * u (x - y)) volume := by
  have hKint := integrable_scaledKernel hK hσ
  refine (hKint.norm.const_mul (max M 0)).mono'
    (hKint.aestronglyMeasurable.mul
      (hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM (x - y)).trans (le_max_left M 0)) (abs_nonneg _)

private lemma integrableOn_scaledKernel_mul_add {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ : ℝ}
    (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ} (hM : ∀ y, |u y| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ scaledKernel K σ y * u (x + y)) (Set.Ioi 0) volume := by
  have h := integrable_scaledKernel_mul_sub hK hσ (hu.comp continuous_neg) (fun y ↦ hM (-y)) (-x)
  convert h.integrableOn using 1; ext y; congr 2; ring

/-- Odd-cancellation representation of the nonlocal advection field over `(0, ∞)`. -/
lemma advection_eq_integral_Ioi {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M) (x : ℝ) :
    advection K χ σ u x =
      χ * ∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hint := integrable_scaledKernel_mul_sub hK hσ hu hM x
  have hsplit : (∫ y in Set.Iic (0 : ℝ), scaledKernel K σ y * u (x - y)) +
      (∫ y in Set.Ioi (0 : ℝ), scaledKernel K σ y * u (x - y)) =
      ∫ y, scaledKernel K σ y * u (x - y) := by
    simpa [compl_Iic] using integral_add_compl measurableSet_Iic hint
  have hcomp : ∫ y in Set.Ioi (0 : ℝ), scaledKernel K σ (-y) * u (x - -y) =
      ∫ y in Set.Iic (0 : ℝ), scaledKernel K σ y * u (x - y) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun y ↦ scaledKernel K σ y * u (x - y))
    rwa [neg_zero] at h
  have hneg : ∫ y in Set.Iic (0 : ℝ), scaledKernel K σ y * u (x - y) =
      -(∫ y in Set.Ioi (0 : ℝ), scaledKernel K σ y * u (x + y)) := by
    rw [← hcomp, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [scaledKernel_neg hK, sub_neg_eq_add, neg_mul]
  rw [advection_apply, ← hsplit, hneg, add_comm, ← sub_eq_add_neg,
    ← integral_sub hint.integrableOn (integrableOn_scaledKernel_mul_add hK hσ hu hM x)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (mul_sub _ _ _).symm

/-- Sharp `L^∞` bound on the advection field for nonnegative bounded continuous `u`
(`l:convolution_bounds`): `|v(x)| ≤ (|χ| / 2) M`. -/
theorem abs_advection_le {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ} (hM : ∀ y, 0 ≤ u y ∧ u y ≤ M) (x : ℝ) :
    |advection K χ σ u x| ≤ |χ| / 2 * M := by
  have hbdd : ∀ y, |u y| ≤ M := fun y ↦ by rw [abs_of_nonneg (hM y).1]; exact (hM y).2
  rw [advection_eq_integral_Ioi hK hσ hu ⟨M, hbdd⟩ x, abs_mul]
  have h1 : IntegrableOn (fun y ↦ scaledKernel K σ y * u (x - y)) (Set.Ioi 0) volume :=
    (integrable_scaledKernel_mul_sub hK hσ hu hbdd x).integrableOn
  have h2 := integrableOn_scaledKernel_mul_add hK hσ hu hbdd x
  have hbound : |∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y))| ≤ (1 / 2) * M := by
    calc |∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y))|
        ≤ ∫ y in Set.Ioi 0, |scaledKernel K σ y * (u (x - y) - u (x + y))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Set.Ioi 0, |scaledKernel K σ y| * M := by
          refine setIntegral_mono_on
            ((h1.sub h2).congr_fun (fun y _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioi).abs
            ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const M)
            measurableSet_Ioi fun y _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
          constructor <;> linarith [(hM (x - y)).1, (hM (x - y)).2, (hM (x + y)).1, (hM (x + y)).2]
      _ = (1 / 2) * M := by rw [integral_mul_const, integral_abs_scaledKernel_Ioi hK hσ]
  calc |χ| * |∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y))|
      ≤ |χ| * ((1 / 2) * M) := mul_le_mul_of_nonneg_left hbound (abs_nonneg χ)
    _ = |χ| / 2 * M := by ring

private lemma advection_tendsto_zero_of_tendsto_filter {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ L : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M)
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_sub : ∀ y, Filter.Tendsto (fun x ↦ x - y) l l)
    (hl_add : ∀ y, Filter.Tendsto (fun x ↦ x + y) l l)
    (huL : Filter.Tendsto u l (nhds L)) :
    Filter.Tendsto (advection K χ σ u) l (nhds 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have h0 : Filter.Tendsto
      (fun x ↦ ∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y)))
      l (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ |scaledKernel K σ y| * (2 * M))
      (Eventually.of_forall fun _ ↦
        (integrable_scaledKernel hK hσ).aestronglyMeasurable.restrict.mul
          ((hu.comp (continuous_const.sub continuous_id)).sub
            (hu.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by linarith [abs_sub (u (x - y)) (u (x + y)), hM (x - y), hM (x + y)]) (abs_nonneg _))
      ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const (2 * M))
      (ae_of_all _ fun y ↦ by
        have hd := (huL.comp (hl_sub y)).sub (huL.comp (hl_add y))
        rw [sub_self] at hd; simpa using hd.const_mul (scaledKernel K σ y))
  simp only [integral_zero] at h0
  simpa using (h0.const_mul χ).congr fun x ↦ (advection_eq_integral_Ioi hK hσ hu ⟨M, hM⟩ x).symm

/-- If `u(x) → L` as `x → +∞` and `u` is bounded continuous, then `v(x) → 0` as `x → +∞`. -/
lemma advection_tendsto_zero_of_tendsto_atTop {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ L : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M)
    (huL : Filter.Tendsto u Filter.atTop (nhds L)) :
    Filter.Tendsto (advection K χ σ u) Filter.atTop (nhds 0) :=
  advection_tendsto_zero_of_tendsto_filter hK hσ hu hbdd
    (fun _ ↦ tendsto_id.atTop_add tendsto_const_nhds)
    (fun _ ↦ tendsto_id.atTop_add tendsto_const_nhds) huL

/-- If `u(x) → L` as `x → -∞` and `u` is bounded continuous, then `v(x) → 0` as `x → -∞`. -/
lemma advection_tendsto_zero_of_tendsto_atBot {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ L : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M)
    (huL : Filter.Tendsto u Filter.atBot (nhds L)) :
    Filter.Tendsto (advection K χ σ u) Filter.atBot (nhds 0) :=
  advection_tendsto_zero_of_tendsto_filter hK hσ hu hbdd
    (fun _ ↦ tendsto_id.atBot_add tendsto_const_nhds)
    (fun _ ↦ tendsto_id.atBot_add tendsto_const_nhds) huL

/-! ### Stieltjes measure `dK_σ` and exact derivative formula `v_x` -/

/-- Right-continuous monotone extension of `scaledKernel K σ` on `(0, ∞)`, constant
`-(1 / (2σ))` on `(-∞, 0]`, used to construct the Radon–Stieltjes measure `kernelMeasure K σ`. -/
noncomputable def kernelStieltjes (K : ℝ → ℝ) (σ : ℝ) : StieltjesFunction ℝ := by
  classical
  exact if h : Monotone (fun x : ℝ ↦ if 0 < x then scaledKernel K σ x else -(1 / (2 * σ))) then
    h.stieltjesFunction else 0

/-- Positive Borel–Stieltjes measure `dK_σ` associated to the monotone function `K_σ` on
`(0, ∞)`. -/
noncomputable def kernelMeasure (K : ℝ → ℝ) (σ : ℝ) : Measure ℝ :=
  (kernelStieltjes K σ).measure

section StieltjesMeasure

variable {K : ℝ → ℝ} {σ : ℝ}

private lemma monotone_kernelExtend (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    Monotone (fun x : ℝ ↦ if 0 < x then scaledKernel K σ x else -(1 / (2 * σ))) := by
  intro x y hxy; dsimp only
  split_ifs with hx hy hy
  · exact monotoneOn_scaledKernel_Ioi hK hσ hx hy hxy
  · exact absurd (hx.trans_le hxy) hy
  · exact neg_inv_two_mul_le_scaledKernel hK hσ hy
  · exact le_rfl

private lemma kernelStieltjes_eq_stieltjesFunction (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    kernelStieltjes K σ = (monotone_kernelExtend hK hσ).stieltjesFunction := by
  classical
  unfold kernelStieltjes
  simp only [monotone_kernelExtend hK hσ, ↓reduceDIte]

private lemma kernelStieltjes_eq_of_nonpos (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {x : ℝ} (hx : x ≤ 0) : kernelStieltjes K σ x = -(1 / (2 * σ)) := by
  rw [kernelStieltjes_eq_stieltjesFunction hK hσ, Monotone.stieltjesFunction_eq]
  rcases hx.lt_or_eq with hxlt | rfl
  · refine tendsto_nhds_unique ((monotone_kernelExtend hK hσ).tendsto_rightLim x)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hxlt] with y hy; simp [not_lt.mpr hy.2.le]
  · refine tendsto_nhds_unique ((monotone_kernelExtend hK hσ).tendsto_rightLim 0)
      ((tendsto_scaledKernel_right_zero hK hσ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Set.mem_Ioi.mp hy, ↓reduceIte]

private lemma scaledKernel_le_kernelStieltjes (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {x : ℝ} (hx : 0 < x) : scaledKernel K σ x ≤ kernelStieltjes K σ x := by
  rw [kernelStieltjes_eq_stieltjesFunction hK hσ, Monotone.stieltjesFunction_eq]
  simpa [hx] using (monotone_kernelExtend hK hσ).le_rightLim le_rfl (x := x)

private lemma kernelStieltjes_nonpos (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (x : ℝ) :
    kernelStieltjes K σ x ≤ 0 := by
  rw [kernelStieltjes_eq_stieltjesFunction hK hσ, Monotone.stieltjesFunction_eq]
  refine le_of_tendsto ((monotone_kernelExtend hK hσ).tendsto_rightLim x) ?_
  filter_upwards [self_mem_nhdsWithin] with y _
  split_ifs with hy
  · exact scaledKernel_nonpos_of_pos hK hσ hy
  · linarith [show 0 < 1 / (2 * σ) by positivity]

private lemma kernelStieltjes_tendsto_atBot (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    Filter.Tendsto (kernelStieltjes K σ) Filter.atBot (nhds (-(1 / (2 * σ)))) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    exact (kernelStieltjes_eq_of_nonpos hK hσ hx).symm

private lemma kernelStieltjes_tendsto_atTop (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    Filter.Tendsto (kernelStieltjes K σ) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_scaledKernel_atTop hK hσ) tendsto_const_nhds
    (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        exact scaledKernel_le_kernelStieltjes hK hσ hx)
    (Eventually.of_forall fun x ↦ kernelStieltjes_nonpos hK hσ x)

/-- `kernelMeasure K σ` is a finite measure when `K` is admissible and `σ > 0`. -/
lemma isFiniteMeasure_kernelMeasure (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    IsFiniteMeasure (kernelMeasure K σ) :=
  (kernelStieltjes K σ).isFiniteMeasure
    (kernelStieltjes_tendsto_atBot hK hσ) (kernelStieltjes_tendsto_atTop hK hσ)

/-- Total mass of `kernelMeasure K σ` on `(0, ∞)` is `ENNReal.ofReal (1 / (2σ))`. -/
lemma kernelMeasure_Ioi_zero (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    kernelMeasure K σ (Set.Ioi 0) = ENNReal.ofReal (1 / (2 * σ)) := by
  rw [kernelMeasure, (kernelStieltjes K σ).measure_Ioi (kernelStieltjes_tendsto_atTop hK hσ) 0,
    kernelStieltjes_eq_of_nonpos hK hσ le_rfl, zero_sub, neg_neg]

private lemma kernelMeasure_real_Ioi (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (y : ℝ) :
    (kernelMeasure K σ).real (Set.Ioi y) = -kernelStieltjes K σ y := by
  rw [Measure.real, kernelMeasure,
    (kernelStieltjes K σ).measure_Ioi (kernelStieltjes_tendsto_atTop hK hσ) y, zero_sub,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (kernelStieltjes_nonpos hK hσ y))]

/-- Real-valued total mass of `kernelMeasure K σ` on `(0, ∞)` is `1 / (2σ)`. -/
lemma kernelMeasure_real_Ioi_zero (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    (kernelMeasure K σ).real (Set.Ioi 0) = 1 / (2 * σ) := by
  rw [kernelMeasure_real_Ioi hK hσ 0, kernelStieltjes_eq_of_nonpos hK hσ le_rfl, neg_neg]

/-- Tail bound on `kernelMeasure K σ` for `L > 0`: `μ((L, ∞)) ≤ -K_σ(L)`. -/
lemma kernelMeasure_real_Ioi_le (hK : IsAdmissibleKernel K) {L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    (kernelMeasure K σ).real (Set.Ioi L) ≤ -scaledKernel K σ L := by
  rw [kernelMeasure_real_Ioi hK hσ L]
  exact neg_le_neg (scaledKernel_le_kernelStieltjes hK hσ hL)

private lemma integral_const_kernelMeasure_Ioi (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (c : ℝ) :
    ∫ _ in Set.Ioi 0, c ∂(kernelMeasure K σ) = 1 / (2 * σ) * c := by
  rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]

private lemma kernelStieltjes_ae_eq_scaledKernel (hK : IsAdmissibleKernel K) (hσ : 0 < σ) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)), kernelStieltjes K σ y = scaledKernel K σ y := by
  have hae : ∀ᵐ y ∂volume, ContinuousAt
      (fun x : ℝ ↦ if 0 < x then scaledKernel K σ x else -(1 / (2 * σ))) y := by
    rw [ae_iff]
    simpa using (monotone_kernelExtend hK hσ).countable_not_continuousAt.measure_zero volume
  filter_upwards [ae_restrict_of_ae hae, self_mem_ae_restrict measurableSet_Ioi] with y hycont hy0
  rw [kernelStieltjes_eq_stieltjesFunction hK hσ, Monotone.stieltjesFunction_eq,
    hycont.continuousWithinAt.rightLim_eq]
  simp only [Set.mem_Ioi.mp hy0, ↓reduceIte]

end StieltjesMeasure

/-- The exact derivative expression (`e:v_x`) for the nonlocal advection field:
`v_x(x) = -(χ / σ) u(x) + χ ∫_{(0, ∞)} (u(x - y) + u(x + y)) dK_σ(y)`. -/
noncomputable def advectionDeriv (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(χ / σ) * u x + χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ)

lemma advectionDeriv_def (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) :
    advectionDeriv K χ σ u =
      fun x ↦ -(χ / σ) * u x + χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) :=
  rfl

lemma advectionDeriv_apply (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    advectionDeriv K χ σ u x =
      -(χ / σ) * u x + χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ) := rfl

private lemma integrable_symSum_kernelMeasure {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ M : ℝ}
    (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hM : ∀ y, |u y| ≤ M) (x : ℝ) :
    Integrable (fun y ↦ u (x - y) + u (x + y)) ((kernelMeasure K σ).restrict (Set.Ioi 0)) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  refine (integrable_const (2 * M)).mono'
    ((hu.comp (continuous_const.sub continuous_id)).add
      (hu.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_add_le (u (x - y)) (u (x + y)), hM (x - y), hM (x + y)])

private lemma integral_Ioi_id_kernelMeasure {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ : ℝ}
    (hσ : 0 < σ) : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioi 0) (kernelMeasure K σ) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  let μ₀ := (kernelMeasure K σ).restrict (Set.Ioi (0 : ℝ))
  let ν₀ := volume.restrict (Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ → ℝ≥0∞ := fun y t ↦ if y < t then 1 else 0
  have hmeas : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const
  have hlhs : ∫⁻ y, (∫⁻ t, g y t ∂μ₀) ∂ν₀ < ⊤ := by
    rw [show ∫⁻ y, (∫⁻ t, g y t ∂μ₀) ∂ν₀ = ∫⁻ y in Set.Ioi 0, ENNReal.ofReal |scaledKernel K σ y|
        from lintegral_congr_ae <| by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
        kernelStieltjes_ae_eq_scaledKernel hK hσ] with y hy hyeq
      rw [show (fun t ↦ g y t) = (Set.Ioi y).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
            ext t; by_cases h : y < t <;> simp [g, h],
        lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hy.le,
        kernelMeasure, (kernelStieltjes K σ).measure_Ioi (kernelStieltjes_tendsto_atTop hK hσ) y,
        zero_sub, hyeq, abs_of_nonpos (scaledKernel_nonpos_of_pos hK hσ hy)]]
    simpa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)] using
      (integrable_scaledKernel hK hσ).abs.integrableOn.hasFiniteIntegral
  have hrhs : ∫⁻ t, (∫⁻ y, g y t ∂ν₀) ∂μ₀ =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal t ∂(kernelMeasure K σ) := lintegral_congr_ae <| by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t _
    rw [show (fun y ↦ g y t) = (Set.Iio t).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
          ext y; by_cases h : y < t <;> simp [g, h],
      lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  rw [MeasureTheory.lintegral_lintegral_swap (μ := ν₀) (ν := μ₀) hmeas.aemeasurable, hrhs] at hlhs
  refine ⟨continuous_id.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr <|
    (lintegral_congr_ae ?_).trans_lt hlhs⟩
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_pos ht]

private lemma advection_eq_stieltjes_integral {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ}
    (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ} (hM : ∀ y, |u y| ≤ M) (x : ℝ) :
    advection K χ σ u x =
      χ * ∫ t in Set.Ioi 0,
        ((∫ s in x..(x + t), u s) - (∫ s in (x - t)..x, u s)) ∂(kernelMeasure K σ) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  let μ₀ := (kernelMeasure K σ).restrict (Set.Ioi (0 : ℝ))
  let ν₀ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t ↦ if y < t then u (x + y) - u (x - y) else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν₀.prod μ₀) :=
    (((hu.comp (continuous_const.add continuous_fst)).sub
      (hu.comp (continuous_const.sub continuous_fst))).measurable.ite
      (measurableSet_lt measurable_fst measurable_snd) measurable_const).aestronglyMeasurable
  have hdom_ind : ∀ t : ℝ, Integrable ((Set.Iio t).indicator (fun _ : ℝ ↦ 2 * M)) ν₀ := fun t ↦ by
    rw [integrable_indicator_iff measurableSet_Iio]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hbound_pt : ∀ t y, ‖F y t‖ ≤ (Set.Iio t).indicator (fun _ : ℝ ↦ 2 * M) y := fun t y ↦ by
    by_cases hyt : y < t
    · simp only [F, hyt, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hyt), Real.norm_eq_abs]
      linarith [abs_sub (u (x + y)) (u (x - y)), hM (x + y), hM (x - y)]
    · simp [F, hyt]
  have hF_int : Integrable (Function.uncurry F) (ν₀.prod μ₀) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨ae_of_all _ fun t ↦ (hdom_ind t).mono'
      ((((hu.comp (continuous_const.add continuous_id)).sub
        (hu.comp (continuous_const.sub continuous_id))).measurable.ite
        (measurableSet_lt measurable_id measurable_const) measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ hbound_pt t y),
      ((integral_Ioi_id_kernelMeasure hK hσ).const_mul (2 * M)).mono'
        hF_meas.norm.prod_swap.integral_prod_right' ?_⟩
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hdom_ind t)
      (ae_of_all _ fun y ↦ hbound_pt t y)).trans_eq ?_
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.le, mul_comm]
  have hlhs : ∫ y, (∫ t, F y t ∂μ₀) ∂ν₀ =
      ∫ y in Set.Ioi 0, scaledKernel K σ y * (u (x - y) - u (x + y)) := integral_congr_ae <| by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
      kernelStieltjes_ae_eq_scaledKernel hK hσ] with y hy hyeq
    rw [show (fun t ↦ F y t) = (Set.Ioi y).indicator (fun _ ↦ u (x + y) - u (x - y)) by
          ext t; by_cases h : y < t <;> simp [F, h],
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hy.le,
      ← Measure.real, kernelMeasure_real_Ioi hK hσ y, hyeq]; ring
  have hrhs : ∫ t, (∫ y, F y t ∂ν₀) ∂μ₀ =
      ∫ t in Set.Ioi 0, ((∫ s in x..(x + t), u s) - (∫ s in (x - t)..x, u s))
        ∂(kernelMeasure K σ) := integral_congr_ae <| by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ha : IntervalIntegrable (fun y ↦ u (x + y)) volume 0 t :=
      (hu.comp (continuous_const.add continuous_id)).intervalIntegrable 0 t
    have hb : IntervalIntegrable (fun y ↦ u (x - y)) volume 0 t :=
      (hu.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t
    rw [show (fun y ↦ F y t) = (Set.Iio t).indicator (fun y ↦ u (x + y) - u (x - y)) by
          ext y; by_cases h : y < t <;> simp [F, h],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_sub ha hb,
      show ∫ y in (0 : ℝ)..t, u (x + y) = ∫ s in x..(x + t), u s by
        simp [intervalIntegral.integral_comp_add_left],
      show ∫ y in (0 : ℝ)..t, u (x - y) = ∫ s in (x - t)..x, u s by
        simp [intervalIntegral.integral_comp_sub_left]]
  rw [advection_eq_integral_Ioi hK hσ hu ⟨M, hM⟩ x, ← hlhs,
    MeasureTheory.integral_integral_swap hF_int, hrhs]

private lemma hasDerivAt_window_diff {u : ℝ → ℝ} (hu : Continuous u) (t x : ℝ) :
    HasDerivAt (fun z ↦ (∫ s in z..(z + t), u s) - (∫ s in (z - t)..z, u s))
      (-2 * u x + (u (x - t) + u (x + t))) x := by
  have hprim : ∀ a, HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, u s) (u a) a := fun a ↦
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  have h1 : HasDerivAt (fun z ↦ ∫ s in z..(z + t), u s) (u (x + t) - u x) x := by
    rw [show (fun z ↦ ∫ s in z..(z + t), u s) =
        fun z ↦ (∫ s in (0 : ℝ)..(z + t), u s) - (∫ s in (0 : ℝ)..z, u s) from funext fun z ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hu.intervalIntegrable 0 z) (hu.intervalIntegrable z (z + t))]]
    exact (show HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..(z + t), u s) (u (x + t)) x by
      simpa [Function.comp_def] using (hprim (x + t)).comp x ((hasDerivAt_id x).add_const t)).sub
      (hprim x)
  have h2 : HasDerivAt (fun z ↦ ∫ s in (z - t)..z, u s) (u x - u (x - t)) x := by
    rw [show (fun z ↦ ∫ s in (z - t)..z, u s) =
        fun z ↦ (∫ s in (0 : ℝ)..z, u s) - (∫ s in (0 : ℝ)..(z - t), u s) from funext fun z ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hu.intervalIntegrable 0 (z - t)) (hu.intervalIntegrable (z - t) z)]]
    exact (hprim x).sub (show HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..(z - t), u s) (u (x - t)) x by
      simpa [Function.comp_def] using (hprim (x - t)).comp x ((hasDerivAt_id x).sub_const t))
  convert h1.sub h2 using 1; ring

/-- Exact differentiability (`e:v_x`) of the nonlocal advection field `v = χ (K_σ * u)` for any
continuous bounded `u : ℝ → ℝ`. -/
theorem hasDerivAt_advection {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M) (x : ℝ) :
    HasDerivAt (advection K χ σ u) (advectionDeriv K χ σ u x) x := by
  obtain ⟨M, hM⟩ := hbdd
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  let μ₀ := (kernelMeasure K σ).restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun z t ↦ (∫ s in z..(z + t), u s) - (∫ s in (z - t)..z, u s)
  have hF_cont : ∀ z, Continuous (F z) := fun z ↦
    ((intervalIntegral.continuous_primitive (fun a b ↦ hu.intervalIntegrable (μ := volume) a b)
      z).comp (continuous_const.add continuous_id)).sub <| by
        rw [show (fun t ↦ ∫ s in (z - t)..z, u s) = fun t ↦ -(∫ s in z..(z - t), u s) from
          funext fun t ↦ intervalIntegral.integral_symm z (z - t)]
        exact ((intervalIntegral.continuous_primitive
          (fun a b ↦ hu.intervalIntegrable (μ := volume) a b) z).comp
          (continuous_const.sub continuous_id)).neg
  have hF_int : Integrable (F x) μ₀ := by
    refine ((integral_Ioi_id_kernelMeasure hK hσ).const_mul (2 * M)).mono'
      (hF_cont x).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hbd : ∀ a b, |b - a| = t → |∫ s in a..b, u s| ≤ M * t := fun a b hab ↦ by
      simpa [Real.norm_eq_abs, hab] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := b) (f := u) (C := M) (fun s _ ↦ by simpa [Real.norm_eq_abs] using hM s)
    rw [Real.norm_eq_abs]
    linarith [abs_sub (∫ s in x..(x + t), u s) (∫ s in (x - t)..x, u s),
      hbd x (x + t) (by simp [abs_of_pos ht]), hbd (x - t) x (by simp [abs_of_pos ht])]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₀)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable) hF_int
    (continuous_const.add ((hu.comp (continuous_const.sub continuous_id)).add
      (hu.comp (continuous_const.add continuous_id)))).aestronglyMeasurable
    (ae_of_all _ fun t z _ ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |-2 * u z| = 2 * |u z| := by rw [abs_mul, abs_neg, abs_of_pos two_pos]
      linarith [abs_add_le (-2 * u z) (u (z - t) + u (z + t)),
        abs_add_le (u (z - t)) (u (z + t)), hM z, hM (z - t), hM (z + t)])
    (integrable_const (4 * M))
    (ae_of_all _ fun t z _ ↦ hasDerivAt_window_diff hu t z)).2.const_mul χ
  rw [show (fun z ↦ χ * ∫ t, F z t ∂μ₀) = advection K χ σ u from
    funext fun z ↦ (advection_eq_stieltjes_integral hK hσ hu hM z).symm] at hderiv
  have hval : χ * ∫ t, (-2 * u x + (u (x - t) + u (x + t))) ∂μ₀ = advectionDeriv K χ σ u x := by
    rw [integral_add (integrable_const _) (integrable_symSum_kernelMeasure hK hσ hu hM x),
      integral_const_kernelMeasure_Ioi hK hσ, advectionDeriv_apply, mul_add]
    congr 1; field_simp [hσ.ne']
  rwa [hval] at hderiv

/-- Continuity of `advectionDeriv K χ σ u` for continuous bounded `u`. -/
lemma continuous_advectionDeriv {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M) :
    Continuous (advectionDeriv K χ σ u) := by
  obtain ⟨M, hM⟩ := hbdd
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  refine (continuous_const.mul hu).add <| continuous_const.mul <|
    MeasureTheory.continuous_of_dominated (bound := fun _ ↦ 2 * M)
      (fun _ ↦ ((hu.comp (continuous_const.sub continuous_id)).add
        (hu.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_add_le (u (x - y)) (u (x + y)), hM (x - y), hM (x + y)])
      (integrable_const (2 * M))
      (ae_of_all _ fun _ ↦ (hu.comp (continuous_id.sub continuous_const)).add
        (hu.comp (continuous_id.add continuous_const)))

/-- `C¹` regularity of the nonlocal advection field `v = χ (K_σ * u)` for bounded continuous `u`. -/
theorem contDiff_one_advection {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M) :
    ContDiff ℝ 1 (advection K χ σ u) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_advection hK hσ hu hbdd x).differentiableAt, ?_⟩
  rw [show deriv (advection K χ σ u) = advectionDeriv K χ σ u from
    funext fun x ↦ (hasDerivAt_advection hK hσ hu hbdd x).deriv]
  exact continuous_advectionDeriv hK hσ hu hbdd

/-- Sharp `L^∞` bound on `v_x` for nonnegative bounded continuous `u`
(`l:convolution_bounds`): `|v_x(x)| ≤ (|χ| / σ) M`. -/
theorem abs_advectionDeriv_le {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ} (hM : ∀ y, 0 ≤ u y ∧ u y ≤ M) (x : ℝ) :
    |advectionDeriv K χ σ u x| ≤ |χ| / σ * M := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hbdd : ∀ y, |u y| ≤ M := fun y ↦ by rw [abs_of_nonneg (hM y).1]; exact (hM y).2
  let μ₀ := (kernelMeasure K σ).restrict (Set.Ioi (0 : ℝ))
  have hB0 : 0 ≤ ∫ y, (u (x - y) + u (x + y)) ∂μ₀ :=
    integral_nonneg fun y ↦ add_nonneg (hM _).1 (hM _).1
  have hB1 : ∫ y, (u (x - y) + u (x + y)) ∂μ₀ ≤ M / σ := by
    calc ∫ y, (u (x - y) + u (x + y)) ∂μ₀ ≤ ∫ _ : ℝ, (2 * M) ∂μ₀ :=
          integral_mono (integrable_symSum_kernelMeasure hK hσ hu hbdd x) (integrable_const (2 * M))
            fun y ↦ by linarith [(hM (x - y)).2, (hM (x + y)).2]
      _ = 1 / (2 * σ) * (2 * M) := integral_const_kernelMeasure_Ioi hK hσ (2 * M)
      _ = M / σ := by field_simp [hσ.ne']
  have hA0 : 0 ≤ u x / σ := div_nonneg (hM x).1 hσ.le
  have hA1 : u x / σ ≤ M / σ := div_le_div_of_nonneg_right (hM x).2 hσ.le
  rw [show advectionDeriv K χ σ u x = χ * (∫ y, (u (x - y) + u (x + y)) ∂μ₀ - u x / σ) by
    rw [advectionDeriv_apply]; ring, abs_mul]
  calc |χ| * |∫ y, (u (x - y) + u (x + y)) ∂μ₀ - u x / σ| ≤ |χ| * (M / σ) :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg χ)
    _ = |χ| / σ * M := by ring

/-! ### Stability, Lipschitz, and dominated convergence estimates -/

section Stability

variable {K : ℝ → ℝ} {χ σ : ℝ}

/-- Uniform `L^∞` stability of the advection operator: if `|u₁ - u₂| ≤ M` everywhere, then
`|v₁(x) - v₂(x)| ≤ |χ| M`. -/
lemma abs_advection_sub_le (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hbdd₁ : ∃ M₁, ∀ y, |u₁ y| ≤ M₁) {M : ℝ} (hM : ∀ y, |u₁ y - u₂ y| ≤ M) (x : ℝ) :
    |advection K χ σ u₁ x - advection K χ σ u₂ x| ≤ |χ| * M := by
  obtain ⟨M₁, hM₁⟩ := hbdd₁
  have hM₂ : ∀ y, |u₂ y| ≤ M₁ + M := fun y ↦ by
    have h := abs_sub_abs_le_abs_sub (u₂ y) (u₁ y); rw [abs_sub_comm] at h; linarith [hM₁ y, hM y]
  have hint₁ := integrable_scaledKernel_mul_sub hK hσ hu₁ hM₁ x
  have hint₂ := integrable_scaledKernel_mul_sub hK hσ hu₂ hM₂ x
  have hsub : advection K χ σ u₁ x - advection K χ σ u₂ x =
      χ * ∫ y, scaledKernel K σ y * (u₁ (x - y) - u₂ (x - y)) := by
    rw [advection_apply, advection_apply, ← mul_sub, ← integral_sub hint₁ hint₂]
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ (mul_sub _ _ _).symm)
  rw [hsub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg χ)
  calc |∫ y, scaledKernel K σ y * (u₁ (x - y) - u₂ (x - y))|
      ≤ ∫ y, |scaledKernel K σ y * (u₁ (x - y) - u₂ (x - y))| := abs_integral_le_integral_abs
    _ ≤ ∫ y, |scaledKernel K σ y| * M :=
        integral_mono ((hint₁.sub hint₂).congr (ae_of_all _ fun y ↦ (mul_sub _ _ _).symm)).abs
          ((integrable_scaledKernel hK hσ).abs.mul_const M) fun y ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM (x - y)) (abs_nonneg _)
    _ = M := by rw [integral_mul_const, integral_abs_scaledKernel hK hσ, one_mul]

/-- Uniform `L^∞` stability of the advection derivative: if `|u₁ - u₂| ≤ M` everywhere, then
`|v₁'(x) - v₂'(x)| ≤ (2 |χ| / σ) M`. -/
lemma abs_advectionDeriv_sub_le (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hbdd₁ : ∃ M₁, ∀ y, |u₁ y| ≤ M₁) {M : ℝ} (hM : ∀ y, |u₁ y - u₂ y| ≤ M) (x : ℝ) :
    |advectionDeriv K χ σ u₁ x - advectionDeriv K χ σ u₂ x| ≤ 2 * |χ| / σ * M := by
  obtain ⟨M₁, hM₁⟩ := hbdd₁
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hM₂ : ∀ y, |u₂ y| ≤ M₁ + M := fun y ↦ by
    have h := abs_sub_abs_le_abs_sub (u₂ y) (u₁ y); rw [abs_sub_comm] at h; linarith [hM₁ y, hM y]
  let μ₀ := (kernelMeasure K σ).restrict (Set.Ioi (0 : ℝ))
  have hint₁ := integrable_symSum_kernelMeasure hK hσ hu₁ hM₁ x
  have hint₂ := integrable_symSum_kernelMeasure hK hσ hu₂ hM₂ x
  have hsub : advectionDeriv K χ σ u₁ x - advectionDeriv K χ σ u₂ x =
      χ * (-(1 / σ) * (u₁ x - u₂ x) +
        ∫ y, ((u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) ∂μ₀) := by
    rw [advectionDeriv_apply, advectionDeriv_apply]
    have hi : ∫ y, (u₁ (x - y) + u₁ (x + y)) ∂μ₀ - ∫ y, (u₂ (x - y) + u₂ (x + y)) ∂μ₀ =
        ∫ y, ((u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) ∂μ₀ := by
      rw [← integral_sub hint₁ hint₂]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [show -(χ / σ) * u₁ x + χ * ∫ y, (u₁ (x - y) + u₁ (x + y)) ∂μ₀ -
        (-(χ / σ) * u₂ x + χ * ∫ y, (u₂ (x - y) + u₂ (x + y)) ∂μ₀) =
        χ * (-(1 / σ) * (u₁ x - u₂ x) +
          (∫ y, (u₁ (x - y) + u₁ (x + y)) ∂μ₀ - ∫ y, (u₂ (x - y) + u₂ (x + y)) ∂μ₀)) by ring, hi]
  rw [hsub, abs_mul]
  have hint_diff : Integrable
      (fun y ↦ (u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) μ₀ :=
    (hint₁.sub hint₂).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hbound_int : |∫ y, ((u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) ∂μ₀| ≤ M / σ := by
    calc |∫ y, ((u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) ∂μ₀|
        ≤ ∫ y, |(u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (2 * M) ∂μ₀ := integral_mono hint_diff.abs (integrable_const (2 * M)) fun y ↦ by
          linarith [abs_add_le (u₁ (x - y) - u₂ (x - y)) (u₁ (x + y) - u₂ (x + y)),
            hM (x - y), hM (x + y)]
      _ = 1 / (2 * σ) * (2 * M) := integral_const_kernelMeasure_Ioi hK hσ (2 * M)
      _ = M / σ := by field_simp [hσ.ne']
  have hterm : |-(1 / σ) * (u₁ x - u₂ x)| ≤ M / σ := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hσ)]
    calc 1 / σ * |u₁ x - u₂ x| ≤ 1 / σ * M :=
          mul_le_mul_of_nonneg_left (hM x) (one_div_nonneg.mpr hσ.le)
      _ = M / σ := by ring
  calc |χ| * |-(1 / σ) * (u₁ x - u₂ x) +
        ∫ y, ((u₁ (x - y) - u₂ (x - y)) + (u₁ (x + y) - u₂ (x + y))) ∂μ₀|
      ≤ |χ| * (M / σ + M / σ) :=
        mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hterm hbound_int)) (abs_nonneg χ)
    _ = 2 * |χ| / σ * M := by ring

/-- Lipschitz regularity of `v_x`: if `u` is bounded and `L`-Lipschitz, then
`advectionDeriv K χ σ u` is `(2 |χ| / σ * L)`-Lipschitz. -/
lemma lipschitz_advectionDeriv (hK : IsAdmissibleKernel K) {L : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hbdd : ∃ M, ∀ y, |u y| ≤ M) (hL : ∀ x y, |u x - u y| ≤ L * |x - y|)
    (x₁ x₂ : ℝ) :
    |advectionDeriv K χ σ u x₁ - advectionDeriv K χ σ u x₂| ≤
      2 * |χ| / σ * L * |x₁ - x₂| := by
  have hL0 : 0 ≤ L := by have h := hL 1 0; norm_num at h; exact (abs_nonneg _).trans h
  have hu : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hL x y).continuous
  obtain ⟨M, hM⟩ := hbdd
  have hshift : ∀ z, advectionDeriv K χ σ u z =
      advectionDeriv K χ σ (fun y ↦ u (z + y)) 0 := fun z ↦ by
    simp only [advectionDeriv_apply, add_zero, zero_sub, zero_add]; rfl
  rw [hshift x₁, hshift x₂]
  have h := abs_advectionDeriv_sub_le hK (χ := χ) hσ
    (hu.comp (continuous_const.add continuous_id)) (hu.comp (continuous_const.add continuous_id))
    ⟨M, fun y ↦ hM (x₁ + y)⟩ (M := L * |x₁ - x₂|)
    (fun y ↦ by simpa [add_sub_add_right_eq_sub] using hL (x₁ + y) (x₂ + y)) 0
  have hring : 2 * |χ| / σ * (L * |x₁ - x₂|) = 2 * |χ| / σ * L * |x₁ - x₂| := by ring
  simpa only [Function.comp_def, Pi.add_apply, id_eq, hring] using h

/-- Dominated convergence for the advection operator `v`. -/
lemma tendsto_advection_of_dominated (hK : IsAdmissibleKernel K) {M : ℝ} (hσ : 0 < σ)
    {uSeq : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (hcont : ∀ n, Continuous (uSeq n))
    (hM : ∀ n y, |uSeq n y| ≤ M)
    (hlim : ∀ y, Filter.Tendsto (fun n ↦ uSeq n y) Filter.atTop (nhds (u y))) (x : ℝ) :
    Filter.Tendsto (fun n ↦ advection K χ σ (uSeq n) x) Filter.atTop
      (nhds (advection K χ σ u x)) := by
  have h0 : Filter.Tendsto (fun n ↦ ∫ y, scaledKernel K σ y * uSeq n (x - y)) Filter.atTop
      (nhds (∫ y, scaledKernel K σ y * u (x - y))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦ |scaledKernel K σ y| * M)
      (fun n ↦ (integrable_scaledKernel hK hσ).aestronglyMeasurable.mul
        ((hcont n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ((integrable_scaledKernel hK hσ).abs.mul_const M)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM n (x - y)) (abs_nonneg _))
      (ae_of_all _ fun y ↦ (hlim (x - y)).const_mul (scaledKernel K σ y))
  simpa only [advection_apply] using h0.const_mul χ

/-- Dominated convergence for the advection derivative `v_x`. -/
lemma tendsto_advectionDeriv_of_dominated (hK : IsAdmissibleKernel K) {M : ℝ} (hσ : 0 < σ)
    {uSeq : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (hcont : ∀ n, Continuous (uSeq n))
    (hM : ∀ n y, |uSeq n y| ≤ M)
    (hlim : ∀ y, Filter.Tendsto (fun n ↦ uSeq n y) Filter.atTop (nhds (u y))) (x : ℝ) :
    Filter.Tendsto (fun n ↦ advectionDeriv K χ σ (uSeq n) x) Filter.atTop
      (nhds (advectionDeriv K χ σ u x)) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have h0 : Filter.Tendsto
      (fun n ↦ ∫ y in Set.Ioi 0, (uSeq n (x - y) + uSeq n (x + y)) ∂(kernelMeasure K σ))
      Filter.atTop
      (nhds (∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      (fun n ↦ (((hcont n).comp (continuous_const.sub continuous_id)).add
        ((hcont n).comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (integrable_const (2 * M))
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_add_le (uSeq n (x - y)) (uSeq n (x + y)), hM n (x - y), hM n (x + y)])
      (ae_of_all _ fun y ↦ (hlim (x - y)).add (hlim (x + y)))
  exact ((hlim x).const_mul (-(χ / σ))).add (h0.const_mul χ)

end Stability

/-! ### Concrete intended-domain witness: the Keller–Segel kernel -/

/-- The Keller–Segel chemotaxis kernel `K(x) = -(sign(x) / 2) e^{-|x|}` (`r:K`(i)). -/
noncomputable def kellerSegelKernel (x : ℝ) : ℝ :=
  if 0 < x then -(1 / 2) * Real.exp (-x) else if x < 0 then (1 / 2) * Real.exp x else 0

lemma kellerSegelKernel_def :
    kellerSegelKernel = fun x : ℝ ↦
      if 0 < x then -(1 / 2) * Real.exp (-x) else if x < 0 then (1 / 2) * Real.exp x else 0 := rfl

lemma kellerSegelKernel_apply (x : ℝ) :
    kellerSegelKernel x =
      if 0 < x then -(1 / 2) * Real.exp (-x) else if x < 0 then (1 / 2) * Real.exp x else 0 := rfl

private lemma integrable_kellerSegelKernel : MeasureTheory.Integrable kellerSegelKernel volume := by
  have h1 : IntegrableOn kellerSegelKernel (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).const_mul (-(1 / 2)))
      (fun x hx ↦ by simp [kellerSegelKernel, Set.mem_Ioi.mp hx]) measurableSet_Ioi
  have h2io : IntegrableOn kellerSegelKernel (Set.Iio 0) volume :=
    IntegrableOn.congr_fun
      (IntegrableOn.mono_set ((integrableOn_exp_Iic 0).const_mul (1 / 2)) Set.Iio_subset_Iic_self)
      (fun x hx ↦ by
        simp [kellerSegelKernel, Set.mem_Iio.mp hx, not_lt.mpr (Set.mem_Iio.mp hx).le])
      measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio (f := kellerSegelKernel) (b := 0)).mpr h2io).union
    h1

private lemma kellerSegelKernel_odd (x : ℝ) : kellerSegelKernel (-x) = -kellerSegelKernel x := by
  simp only [kellerSegelKernel]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp
  · simp [hx, neg_lt_zero.mpr hx, not_lt.mpr hx.le]

private lemma kernelAntideriv_kellerSegelKernel (x : ℝ) :
    kernelAntideriv kellerSegelKernel x = (1 / 2) * Real.exp (-|x|) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      kernelAntideriv kellerSegelKernel t = (1 / 2) * Real.exp (-t) := fun t ht ↦ by
    have hcongr : ∫ y in Set.Ioi t, kellerSegelKernel y =
        ∫ y in Set.Ioi t, -(1 / 2 : ℝ) * Real.exp (-y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        simp [kellerSegelKernel, ht.trans_lt hy]
    rw [kernelAntideriv_def, hcongr, integral_const_mul, integral_exp_neg_Ioi t]; ring
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, hnonneg x hx]
  · rw [← kernelAntideriv_neg_of_odd integrable_kellerSegelKernel kellerSegelKernel_odd x,
      hnonneg (-x) (neg_nonneg.mpr hx), abs_of_nonpos hx]

/-- The Keller–Segel exponential kernel `kellerSegelKernel` satisfies all standing admissibility
assumptions of arXiv:2102.06065 (`r:K`(i)). -/
theorem isAdmissibleKernel_kellerSegelKernel : IsAdmissibleKernel kellerSegelKernel := by
  refine ⟨integrable_kellerSegelKernel, ?_, kellerSegelKernel_odd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, fun x ↦ ?_⟩
    simp only [kellerSegelKernel]; split_ifs with h1 h2
    · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_one_iff.mpr h2.le]
    · norm_num
  · intro x hx y hy hxy
    simp only [kellerSegelKernel, Set.mem_Iio.mp hx, Set.mem_Iio.mp hy,
      not_lt.mpr (Set.mem_Iio.mp hx).le, not_lt.mpr (Set.mem_Iio.mp hy).le, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) (by norm_num)
  · intro x hx y hy hxy
    simp only [kellerSegelKernel, Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy, ↓reduceIte]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  · intro x hx; simp only [kellerSegelKernel, hx, ↓reduceIte]; linarith [Real.exp_pos (-x)]
  · have hsplit : (∫ x in Set.Iic (0 : ℝ), |kellerSegelKernel x|) +
        (∫ x in Set.Ioi (0 : ℝ), |kellerSegelKernel x|) = ∫ x, |kellerSegelKernel x| := by
      simpa [compl_Iic] using integral_add_compl measurableSet_Iic integrable_kellerSegelKernel.abs
    have hIoi : ∫ x in Set.Ioi (0 : ℝ), |kellerSegelKernel x| = 1 / 2 := by
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), |kellerSegelKernel x| =
          ∫ x in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          simp only [kellerSegelKernel, Set.mem_Ioi.mp hx, ↓reduceIte, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
      rw [hcongr, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    rw [integral_Iic_eq_integral_Ioi_of_even (fun x ↦ by rw [kellerSegelKernel_odd, abs_neg]),
      hIoi] at hsplit; linarith
  · have hc : Continuous (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    have hcont : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2))) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [kellerSegelKernel, Set.mem_Ioi.mp hx, ↓reduceIte]
  · simp_rw [kernelAntideriv_kellerSegelKernel]
    have hcont : Continuous (fun x : ℝ ↦ (1 + |x|) * ((1 / 2) * Real.exp (-|x|))) :=
      (continuous_const.add continuous_abs).mul
        (continuous_const.mul (Real.continuous_exp.comp continuous_abs.neg))
    have hdom : ∀ x : ℝ, ‖(1 + |x|) * ((1 / 2) * Real.exp (-|x|))‖ ≤ Real.exp (-(1 / 2) * |x|) := by
      intro x; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1x : (1 + |x|) * (1 / 2) ≤ Real.exp (|x| / 2) := by
        linarith [Real.add_one_le_exp (|x| / 2)]
      calc (1 + |x|) * ((1 / 2) * Real.exp (-|x|)) = ((1 + |x|) * (1 / 2)) * Real.exp (-|x|) := by
            ring
        _ ≤ Real.exp (|x| / 2) * Real.exp (-|x|) :=
            mul_le_mul_of_nonneg_right h1x (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2) * |x|) := by rw [← Real.exp_add]; congr 1; ring
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).mono'
        hcont.aestronglyMeasurable (by
          filter_upwards [self_mem_ae_restrict measurableSet_Iic] with x hx
          simpa [abs_of_nonpos hx, mul_neg] using hdom x)
    · exact (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).mono'
        hcont.aestronglyMeasurable (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          simpa [abs_of_pos hx] using hdom x)

end Papers.arxiv_2102_06065
