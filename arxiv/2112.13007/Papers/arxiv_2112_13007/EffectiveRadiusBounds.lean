module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.CollisionAndPartition

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Order.Basic

/-!
# Effective Radius Tail Estimates and Main Scaling Theorem

This module formalizes Section 5 (large-distance tail estimates), Section 6 (small-distance tail
estimates), Theorem 1.1, and `Remark 1.3` ($\gamma = 0$) of Mueller and Neuman
(*The Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Large-distance tail estimates (Section 5)**:
   `gaussianReal_abs_gt_le`, `dgffMeasure_effectiveRadius_gt_le`,
   `selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_two` (`d = 2`),
   `selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_three` (`d ≥ 3`), and the $\gamma = 0$
   DGFF bounds `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two`,
   `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_three`, and
   `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero` (`Remark 1.3`).
2. **Small-distance tail estimates (Section 6)**:
   `integral_localTime_sq_ge_of_effectiveRadius_lt` (eq. (6.4)),
   `selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_two` (`d = 2`), and
   `selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_three` (`d ≥ 3`).
3. **Main theorem (Theorem 1.1)**:
   `theorem_main_two` (Theorem 1.1(i)), `theorem_main_three`
   (Theorem 1.1(ii)), and `theorem_main`.

## Main declarations

* `Papers.arxiv_2112_13007.theorem_main_two`: Theorem 1.1(i) (`d = 2`).
* `Papers.arxiv_2112_13007.theorem_main_three`: Theorem 1.1(ii) (`d ≥ 3`).
* `Papers.arxiv_2112_13007.theorem_main`: unified statement of Theorem 1.1.

## Source correspondence

* Section 5 (eq. (5.1), eq. (5.2), `main.tex` lines 1010--1063):
  `dgffMeasure_effectiveRadius_gt_le`,
  `selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_two`,
  `selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_three`.
* Section 6 (eq. (6.1)--eq. (6.5), `main.tex` lines 1064--1113):
  `integral_localTime_sq_ge_of_effectiveRadius_lt`,
  `selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_two`,
  `selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_three`.
* Section 1.3 (Theorem 1.1, `Remark 1.3`, `main.tex` lines 298--340):
  `theorem_main_two`, `theorem_main_three`, `theorem_main`,
  `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two`,
  `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_three`,
  `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Large-Distance Tail Estimates (Section 5) -/

section LargeDistanceTail

/-- Two-sided Gaussian tail bound for centered `W ~ N(0, v)` with `(v : ℝ) ≤ V` and `0 < V`:
`P(|W| > r) ≤ exp(-r^2 / (2 * V))` for `0 < r` (Section 5). -/
theorem gaussianReal_abs_gt_le {v : ℝ≥0} {V r : ℝ} (hV : 0 < V) (hv_le : (v : ℝ) ≤ V)
    (hr : 0 < r) :
    (gaussianReal 0 v).real {y : ℝ | r < |y|} ≤ Real.exp (-r ^ 2 / (2 * V)) := by
  have _ := hV
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, Measure.real,
      Measure.dirac_apply' _ (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hnot : (0 : ℝ) ∉ {y : ℝ | r < |y|} := by
      simp only [Set.mem_ofPred_eq, abs_zero, not_lt]
      exact hr.le
    rw [Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let σ : ℝ := Real.sqrt (v : ℝ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hmap : (gaussianReal 0 v).map (fun y : ℝ ↦ y / σ) = gaussianReal 0 1 := by
      have hcomp : (fun y : ℝ ↦ y / σ) = fun y : ℝ ↦ σ⁻¹ * y := by
        funext y; simp [div_eq_inv_mul]
      rw [hcomp, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [σ, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have hpre : {y : ℝ | r < |y|} = (fun y : ℝ ↦ y / σ) ⁻¹' {t : ℝ | r / σ < |t|} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, abs_div, abs_of_pos hσ_pos,
        div_lt_div_iff_of_pos_right hσ_pos]
    have hsplit :
        {t : ℝ | r / σ < |t|} = Set.Ioi (r / σ) ∪ Set.Iio (-(r / σ)) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
      (x := r / σ) (by positivity)
    have hq_eq :
        ProbabilityTheory.gaussianQ (r / σ) =
          (gaussianReal 0 1).real (Set.Ioi (r / σ)) :=
      ProbabilityTheory.gaussianQ_eq_measureReal_Ioi (r / σ)
    have hneg_eq :
        (gaussianReal 0 1).real (Set.Iio (-(r / σ))) =
          (gaussianReal 0 1).real (Set.Ioi (r / σ)) := by
      have hneg_map : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      rw [Measure.real, Measure.real]
      conv_lhs => rw [← hneg_map]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      have hpre2 : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio (-(r / σ)) = Set.Ioi (r / σ) := by
        ext t; simp
      rw [hpre2]
    have hexp_eq :
        Real.exp (-(r / σ) ^ 2 / 2) = Real.exp (-r ^ 2 / (2 * (v : ℝ))) := by
      congr 1
      have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
      calc
        -(r / σ) ^ 2 / 2 = -(r ^ 2 / σ ^ 2) / 2 := by ring
        _ = -r ^ 2 / (2 * σ ^ 2) := by ring
        _ = -r ^ 2 / (2 * (v : ℝ)) := by rw [hσ2]
    calc
      (gaussianReal 0 v).real {y : ℝ | r < |y|}
        = (gaussianReal 0 1).real {t : ℝ | r / σ < |t|} := by
            rw [hpre, Measure.real, Measure.real, ← hmap,
              Measure.map_apply (measurable_id'.div_const σ)
                (measurableSet_lt measurable_const continuous_abs.measurable)]
      _ ≤ (gaussianReal 0 1).real (Set.Ioi (r / σ)) +
            (gaussianReal 0 1).real (Set.Iio (-(r / σ))) := by
            rw [hsplit]
            exact measureReal_union_le _ _
      _ = 2 * ProbabilityTheory.gaussianQ (r / σ) := by
            rw [hneg_eq, ← hq_eq]
            ring
      _ ≤ 2 * ((1 / 2) * Real.exp (-(r / σ) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hq zero_le_two
      _ = Real.exp (-r ^ 2 / (2 * (v : ℝ))) := by
            rw [hexp_eq]
            ring
      _ ≤ Real.exp (-r ^ 2 / (2 * V)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ r ^ 2 := sq_nonneg _
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)

/-- Law of any single coordinate increment `u ↦ (u z).ofLp i - (u w).ofLp i` under
`dgffMeasure d D N β`. -/
private lemma dgffMeasure_map_increment (d D N : ℕ) (β : ℝ) (i : Fin D) (z w : CubePoint d N) :
    (dgffMeasure d D N β).map (fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i) =
      gaussianReal 0
        (Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i;
          dgffMeasure d D N β].toNNReal) := by
  have hlaw := hasGaussianLaw_dgff_increment d D N β i z w
  have hmeas_f : Measurable (fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i) :=
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
        (continuous_apply z))).sub
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
          (continuous_apply w))) |>.measurable
  have hmean :
      (∫ u : FieldSpace d D N,
        ((u z).ofLp i - (u w).ofLp i) ∂(dgffMeasure d D N β)) = 0 := by
    rw [dgffMeasure_def,
      integral_map (measurable_modeCoordsToField d D N).aemeasurable
        hmeas_f.aestronglyMeasurable]
    have hsum_int :
        (∫ x : ModeIdx d D N → ℝ,
          ((modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i)
          ∂(modeLaw d D N β)) =
        ∑ idx : ModeIdx d D N,
          ∫ x : ModeIdx d D N → ℝ,
            (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx
            ∂(modeLaw d D N β) := by
      have hfn :
          (fun x : ModeIdx d D N → ℝ ↦
            (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i) =
          fun x ↦ ∑ idx : ModeIdx d D N,
            (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx := by
        funext x
        rw [Fintype.sum_prod_type]
        simp only [modeCoordsToField_apply, ← Finset.sum_sub_distrib, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [hfn]
      refine Finset.induction_on Finset.univ (by simp) fun idx s hi ih ↦ ?_
      simp only [Finset.sum_insert hi]
      have h1 :
          Integrable (fun x : ModeIdx d D N → ℝ ↦
            (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx)
            (modeLaw d D N β) := by
        have hev : HasGaussianLaw (fun x : ModeIdx d D N → ℝ ↦ x idx) (modeLaw d D N β) := by
          refine ⟨(measurable_pi_apply idx).aemeasurable, ?_⟩
          rw [modeLaw_def, (measurePreserving_eval _ idx).map_eq]
          infer_instance
        exact (hev.memLp_two.integrable one_le_two).const_mul _
      have h2 :
          Integrable (fun x : ModeIdx d D N → ℝ ↦
            ∑ idx' ∈ s,
              (if idx'.1 = i then eigMode idx'.2.1 z - eigMode idx'.2.1 w else 0) * x idx')
            (modeLaw d D N β) :=
        Finset.induction_on s (integrable_zero _ _ _) fun idx' t hi' iht ↦ by
          simp only [Finset.sum_insert hi']
          have hev : HasGaussianLaw (fun x : ModeIdx d D N → ℝ ↦ x idx') (modeLaw d D N β) := by
            refine ⟨(measurable_pi_apply idx').aemeasurable, ?_⟩
            rw [modeLaw_def, (measurePreserving_eval _ idx').map_eq]
            infer_instance
          exact ((hev.memLp_two.integrable one_le_two).const_mul _).add iht
      rw [integral_add h1 h2, ih]
    rw [hsum_int]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [integral_const_mul]
    have hmp :
        MeasurePreserving (fun x : ModeIdx d D N → ℝ ↦ x idx) (modeLaw d D N β)
          (gaussianReal 0 (modeVariance d N β idx.2)) := by
      rw [modeLaw_def]
      exact measurePreserving_eval _ idx
    have heq_int :
        (∫ x : ModeIdx d D N → ℝ, x idx ∂(modeLaw d D N β)) =
          ∫ t : ℝ, t ∂((modeLaw d D N β).map (fun x : ModeIdx d D N → ℝ ↦ x idx)) := by
      symm
      exact integral_map (measurable_pi_apply idx).aemeasurable
        (measurable_id' (α := ℝ)).aestronglyMeasurable
    rw [heq_int, hmp.map_eq, integral_id_gaussianReal, mul_zero]
  rw [hlaw.map_eq_gaussianReal, hmean]

/-- Union-bound upper tail for `effectiveRadius d D N u` under `dgffMeasure d D N β`
(eq. (5.2)): if every coordinate increment variance is at most `V > 0`, then
`P_N(R_N > r) ≤ (2N+1)^{2d} D exp(-(r / D)^2 / (2 V))`. -/
theorem dgffMeasure_effectiveRadius_gt_le {d D N : ℕ} (hD : 1 ≤ D) {β V r : ℝ}
    (hV : 0 < V) (hr : 0 < r)
    (hvar : ∀ (i : Fin D) (z w : CubePoint d N),
      Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] ≤ V) :
    (dgffMeasure d D N β).real {u : FieldSpace d D N | r < effectiveRadius d D N u} ≤
      ((2 * (N : ℝ) + 1) ^ d) ^ 2 * (D : ℝ) * Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsub :
      {u : FieldSpace d D N | r < effectiveRadius d D N u} ⊆
        ⋃ p ∈ (Finset.univ : Finset (CubePoint d N × CubePoint d N)),
          ⋃ i ∈ (Finset.univ : Finset (Fin D)),
            {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|} := by
    intro u hu
    change r < effectiveRadius d D N u at hu
    rw [effectiveRadius_def, Finset.lt_sup'_iff] at hu
    obtain ⟨p, _, hp⟩ := hu
    have hnorm_le_sum : ‖u p.1 - u p.2‖ ≤ ∑ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i| := by
      have hsq :
          ‖u p.1 - u p.2‖ ^ 2 ≤ (∑ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          (∑ i : Fin D, ‖(u p.1 - u p.2).ofLp i‖ ^ 2)
            = ∑ i : Fin D,
                |(u p.1).ofLp i - (u p.2).ofLp i| * |(u p.1).ofLp i - (u p.2).ofLp i| := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq]
          _ ≤ ∑ i : Fin D,
                |(u p.1).ofLp i - (u p.2).ofLp i| *
                  ∑ j : Fin D, |(u p.1).ofLp j - (u p.2).ofLp j| := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hsingle_i :
                    |(u p.1).ofLp i - (u p.2).ofLp i| ≤
                      ∑ j : Fin D, |(u p.1).ofLp j - (u p.2).ofLp j| :=
                  Finset.single_le_sum (f := fun j : Fin D ↦ |(u p.1).ofLp j - (u p.2).ofLp j|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
                exact mul_le_mul_of_nonneg_left hsingle_i (abs_nonneg _)
          _ = (∑ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i|) ^ 2 := by
                rw [← Finset.sum_mul, sq]
      nlinarith [norm_nonneg (u p.1 - u p.2),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          abs_nonneg ((u p.1).ofLp i - (u p.2).ofLp i)]
    have hex_i : ∃ i : Fin D, r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i| := by
      by_contra hall
      push Not at hall
      have hsum_le :
          (∑ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i|) ≤ ∑ _i : Fin D, (r / (D : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hall i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hD_pos.ne'] at hsum_le
      linarith
    obtain ⟨i, hi⟩ := hex_i
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩⟩
  have hsingle : ∀ (p : CubePoint d N × CubePoint d N) (i : Fin D),
      (dgffMeasure d D N β).real
        {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|} ≤
      Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) := by
    intro p i
    have hmeas_f : Measurable (fun u : FieldSpace d D N ↦ (u p.1).ofLp i - (u p.2).ofLp i) :=
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
          (continuous_apply p.1))).sub
        ((continuous_apply i).comp
          ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
            (continuous_apply p.2))) |>.measurable
    have hmap_eq := dgffMeasure_map_increment d D N β i p.1 p.2
    have hpre :
        {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|} =
          (fun u : FieldSpace d D N ↦ (u p.1).ofLp i - (u p.2).ofLp i) ⁻¹'
            {y : ℝ | r / (D : ℝ) < |y|} := rfl
    have hreal_eq :
        (dgffMeasure d D N β).real
            {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|} =
          (gaussianReal 0
            (Var[fun u : FieldSpace d D N ↦ (u p.1).ofLp i - (u p.2).ofLp i;
              dgffMeasure d D N β].toNNReal)).real {y : ℝ | r / (D : ℝ) < |y|} := by
      rw [hpre, Measure.real, Measure.real, ← hmap_eq,
        Measure.map_apply hmeas_f (measurableSet_lt measurable_const continuous_abs.measurable)]
    rw [hreal_eq]
    have hv_le :
        (Var[fun u : FieldSpace d D N ↦ (u p.1).ofLp i - (u p.2).ofLp i;
          dgffMeasure d D N β].toNNReal : ℝ) ≤ V := by
      rw [Real.coe_toNNReal']
      exact max_le (hvar i p.1 p.2) hV.le
    exact gaussianReal_abs_gt_le hV hv_le (by positivity)
  calc
    (dgffMeasure d D N β).real {u : FieldSpace d D N | r < effectiveRadius d D N u}
      ≤ (dgffMeasure d D N β).real
          (⋃ p ∈ (Finset.univ : Finset (CubePoint d N × CubePoint d N)),
            ⋃ i ∈ (Finset.univ : Finset (Fin D)),
              {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (CubePoint d N × CubePoint d N)),
          (dgffMeasure d D N β).real
            (⋃ i ∈ (Finset.univ : Finset (Fin D)),
              {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ (Finset.univ : Finset (CubePoint d N × CubePoint d N)),
          ∑ i ∈ (Finset.univ : Finset (Fin D)),
            (dgffMeasure d D N β).real
              {u : FieldSpace d D N | r / (D : ℝ) < |(u p.1).ofLp i - (u p.2).ofLp i|} :=
        Finset.sum_le_sum fun p _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (CubePoint d N × CubePoint d N)),
          ∑ _i ∈ (Finset.univ : Finset (Fin D)),
            Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun i _ ↦ hsingle p i
    _ = ((2 * (N : ℝ) + 1) ^ d) ^ 2 * (D : ℝ) * Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_cubePoint,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
          Nat.cast_one]
        ring

/-- Helper asymptotic limit: `(6 * N)^k * exp(-c * N) → 0` as `N → ∞` for `k : ℕ` and
`c > 0`. -/
private lemma tendsto_six_mul_pow_mul_exp_neg_nat (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ (6 * (N : ℝ)) ^ k * Real.exp (-c * (N : ℝ))) atTop (nhds 0) := by
  have hbase :
      Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hscaled :
      Tendsto (fun N : ℕ ↦ (c * (N : ℝ)) ^ k * Real.exp (-(c * (N : ℝ)))) atTop (nhds 0) :=
    hbase.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hconst :
      Tendsto (fun N : ℕ ↦ (6 / c) ^ k * ((c * (N : ℝ)) ^ k * Real.exp (-(c * (N : ℝ)))))
        atTop (nhds 0) := by
    simpa using hscaled.const_mul ((6 / c) ^ k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N _hN
  have hpoly : (6 * (N : ℝ)) ^ k ≤ (6 / c) ^ k * (c * (N : ℝ)) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hcancel : (6 / c) * (c * (N : ℝ)) = 6 * (N : ℝ) := by field_simp [hc.ne']
    linarith
  have hexp_eq : -c * (N : ℝ) = -(c * (N : ℝ)) := neg_mul c (N : ℝ)
  rw [hexp_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

/-- For `3 ≤ N`, `1 ≤ log N`. -/
private lemma one_le_log_natCast {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp1 : Real.exp 1 ≤ (N : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  rwa [Real.le_log_iff_exp_le (by positivity)]

/-- Squeeze-to-zero helper for `measureReal` sequences dominated eventually for `3 ≤ N`. -/
private lemma tendsto_measureReal_zero_of_eventually_ge_three {α : ℕ → Type*}
    [∀ N, MeasurableSpace (α N)] (μ : ∀ N, Measure (α N)) (E : ∀ N, Set (α N))
    {g : ℕ → ℝ} (hg : Tendsto g atTop (nhds 0))
    (hdom : ∀ N : ℕ, 3 ≤ N → (μ N).real (E N) ≤ g N) :
    Tendsto (fun N : ℕ ↦ (μ N).real (E N)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact hdom N hN

/-- Large-distance tail convergence in dimension `d = 2` (Section 5):
there exists `K₀ > 0` independent of `β, γ, N` such that for all `β > 0, γ > 0`,
`Q_N(R_N > K₀ √((β + γ)/β) N (log N)^{3/2}) → 0` as `N → ∞`. -/
theorem selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_two :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure 2 2 N β γ).real
              {u : FieldSpace 2 2 N |
                K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) < effectiveRadius 2 2 N u})
          atTop (nhds 0) := by
  obtain ⟨C_Z, hC_Z, hZ⟩ := log_partitionFunction_ge_two
  let K₀ : ℝ := Real.sqrt (1152 * (C_Z + 1))
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K₀, hK₀_pos, fun {β γ} hβ hγ ↦ ?_⟩
  have hbg_pos : 0 < β + γ := by linarith
  refine tendsto_measureReal_zero_of_eventually_ge_three
    (fun N ↦ selfRepellingMeasure 2 2 N β γ) _
    (tendsto_six_mul_pow_mul_exp_neg_nat 4 hbg_pos) fun N hN ↦ ?_
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_natCast hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let r : ℝ :=
    K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
  have hr_pos : 0 < r := by positivity
  let V : ℝ := 144 * β⁻¹ * (Real.log (N : ℝ)) ^ 2
  have hV_pos : 0 < V := by positivity
  have hmeas_evt :
      MeasurableSet {u : FieldSpace 2 2 N | r < effectiveRadius 2 2 N u} :=
    measurableSet_lt measurable_const (measurable_effectiveRadius 2 2 N)
  have hP := dgffMeasure_effectiveRadius_gt_le (d := 2) (D := 2) (N := N) (by norm_num)
    hV_pos hr_pos fun i z w ↦ variance_dgff_increment_le_two (by omega) hβ i w z
  have hZ_inv :
      (partitionFunction 2 2 N β γ)⁻¹ ≤
        Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
    have hlogZ := hZ N (by omega) hβ hγ.le
    have hZ_pos := partitionFunction_pos (d := 2) (D := 2) (N := N) β hγ.le
    rw [← Real.exp_log hZ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hr_sq :
      (r / 2) ^ 2 / (2 * V) = (C_Z + 1) * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have hK₀_sq : K₀ ^ 2 = 1152 * (C_Z + 1) := Real.sq_sqrt (by positivity)
    have hsqrt_sq : (Real.sqrt ((β + γ) / β)) ^ 2 = (β + γ) / β :=
      Real.sq_sqrt (by positivity)
    have hrpow_sq :
        ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (N : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul hlog_pos.le]
      norm_num
    calc
      (r / 2) ^ 2 / (2 * V)
        = (K₀ ^ 2 * (Real.sqrt ((β + γ) / β)) ^ 2 * (N : ℝ) ^ 2 *
            ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2) /
          (4 * (2 * (144 * β⁻¹ * (Real.log (N : ℝ)) ^ 2))) := by
            dsimp [r, V]; ring
      _ = (1152 * (C_Z + 1) * ((β + γ) / β) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 3) /
          (1152 * β⁻¹ * (Real.log (N : ℝ)) ^ 2) := by
            rw [hK₀_sq, hsqrt_sq, hrpow_sq]; ring
      _ = (C_Z + 1) * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
            field_simp [hβ.ne', hlog_pos.ne']
  have hexp_le :
      Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) *
        Real.exp (-(r / 2) ^ 2 / (2 * V)) ≤
      Real.exp (-(β + γ) * (N : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsub_eq :
        C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) + -(r / 2) ^ 2 / (2 * V) =
          -(β + γ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
      have : -(r / 2) ^ 2 / (2 * V) = -((r / 2) ^ 2 / (2 * V)) := by ring
      rw [this, hr_sq]
      ring
    rw [hsub_eq]
    have hN_le_N2log : (N : ℝ) ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      nlinarith
    nlinarith
  have hpoly_le : (2 * (N : ℝ) + 1) ^ 4 * 2 ≤ (6 * (N : ℝ)) ^ 4 := by
    have h1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have h2 : (2 * (N : ℝ) + 1) ^ 4 ≤ (3 * (N : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h3 : (3 * (N : ℝ)) ^ 4 * 2 ≤ (6 * (N : ℝ)) ^ 4 := by
      have : (6 * (N : ℝ)) ^ 4 = 16 * (3 * (N : ℝ)) ^ 4 := by ring
      nlinarith [show (0 : ℝ) ≤ (3 * (N : ℝ)) ^ 4 by positivity]
    linarith
  calc
    (selfRepellingMeasure 2 2 N β γ).real {u : FieldSpace 2 2 N | r < effectiveRadius 2 2 N u}
      ≤ (partitionFunction 2 2 N β γ)⁻¹ *
          (dgffMeasure 2 2 N β).real {u : FieldSpace 2 2 N | r < effectiveRadius 2 2 N u} :=
        selfRepellingMeasure_real_le_inv_mul β hγ.le hmeas_evt
    _ ≤ Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) *
          (((2 * (N : ℝ) + 1) ^ 2) ^ 2 * 2 * Real.exp (-(r / 2) ^ 2 / (2 * V))) :=
        mul_le_mul hZ_inv (by simpa using hP) measureReal_nonneg (Real.exp_pos _).le
    _ = ((2 * (N : ℝ) + 1) ^ 4 * 2) *
          (Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) *
            Real.exp (-(r / 2) ^ 2 / (2 * V))) := by ring
    _ ≤ (6 * (N : ℝ)) ^ 4 * Real.exp (-(β + γ) * (N : ℝ)) :=
        mul_le_mul hpoly_le hexp_le (by positivity) (by positivity)

/-- Large-distance tail convergence in dimension `d ≥ 3` (Section 5):
there exists `K₀ > 0` independent of `β, γ, N` such that for all `β > 0, γ > 0`,
`Q_N(R_N > K₀ √((β + γ)/β) N^{d/2}) → 0` as `N → ∞`. -/
theorem selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure d d N β γ).real
              {u : FieldSpace d d N |
                K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) ^ ((d : ℝ) / 2) <
                  effectiveRadius d d N u})
          atTop (nhds 0) := by
  obtain ⟨C_Z, hC_Z, hZ⟩ := log_partitionFunction_ge_three hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set C₂ : ℝ := 2 ^ d * (d : ℝ) * 3 ^ (d - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  let K₀ : ℝ := Real.sqrt (2 * (d : ℝ) ^ 2 * C₂ * (C_Z + 1))
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K₀, hK₀_pos, fun {β γ} hβ hγ ↦ ?_⟩
  have hbg_pos : 0 < β + γ := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_six_mul_pow_mul_exp_neg_nat (2 * d + 1) hbg_pos)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop d] with N hN
  have hN_ge_d : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let r : ℝ := K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) ^ ((d : ℝ) / 2)
  have hr_pos : 0 < r := by positivity
  let V : ℝ := C₂ * β⁻¹
  have hV_pos : 0 < V := by positivity
  have hmeas_evt :
      MeasurableSet {u : FieldSpace d d N | r < effectiveRadius d d N u} :=
    measurableSet_lt measurable_const (measurable_effectiveRadius d d N)
  have hP := dgffMeasure_effectiveRadius_gt_le (d := d) (D := d) (N := N) (by omega)
    hV_pos hr_pos fun i z w ↦ variance_dgff_increment_le_three hd (by omega) hβ i w z
  have hZ_inv :
      (partitionFunction d d N β γ)⁻¹ ≤
        Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) := by
    have hlogZ := hZ N (by omega) hβ hγ.le
    have hZ_pos := partitionFunction_pos (d := d) (D := d) (N := N) β hγ.le
    rw [← Real.exp_log hZ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hr_sq :
      (r / (d : ℝ)) ^ 2 / (2 * V) = (C_Z + 1) * (β + γ) * (N : ℝ) ^ d := by
    have hK₀_sq : K₀ ^ 2 = 2 * (d : ℝ) ^ 2 * C₂ * (C_Z + 1) := Real.sq_sqrt (by positivity)
    have hsqrt_sq : (Real.sqrt ((β + γ) / β)) ^ 2 = (β + γ) / β :=
      Real.sq_sqrt (by positivity)
    have hrpow_sq : ((N : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (N : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    calc
      (r / (d : ℝ)) ^ 2 / (2 * V)
        = (K₀ ^ 2 * (Real.sqrt ((β + γ) / β)) ^ 2 * ((N : ℝ) ^ ((d : ℝ) / 2)) ^ 2) /
          ((d : ℝ) ^ 2 * (2 * (C₂ * β⁻¹))) := by
            dsimp [r, V]; ring
      _ = (2 * (d : ℝ) ^ 2 * C₂ * (C_Z + 1) * ((β + γ) / β) * (N : ℝ) ^ d) /
          ((d : ℝ) ^ 2 * (2 * (C₂ * β⁻¹))) := by
            rw [hK₀_sq, hsqrt_sq, hrpow_sq]
      _ = (C_Z + 1) * (β + γ) * (N : ℝ) ^ d := by
            field_simp [hd_pos.ne', hC₂_pos.ne', hβ.ne']
  have hexp_le :
      Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) * Real.exp (-(r / (d : ℝ)) ^ 2 / (2 * V)) ≤
        Real.exp (-(β + γ) * (N : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsub_eq :
        C_Z * (β + γ) * (N : ℝ) ^ d + -(r / (d : ℝ)) ^ 2 / (2 * V) =
          -(β + γ) * (N : ℝ) ^ d := by
      have : -(r / (d : ℝ)) ^ 2 / (2 * V) = -((r / (d : ℝ)) ^ 2 / (2 * V)) := by ring
      rw [this, hr_sq]
      ring
    rw [hsub_eq]
    have hN_le_Nd : (N : ℝ) ≤ (N : ℝ) ^ d := le_self_pow₀ hN_ge1 (by omega)
    nlinarith
  have hpoly_le : ((2 * (N : ℝ) + 1) ^ d) ^ 2 * (d : ℝ) ≤ (6 * (N : ℝ)) ^ (2 * d + 1) := by
    have h1 : 2 * (N : ℝ) + 1 ≤ 6 * (N : ℝ) := by linarith
    have h2 : ((2 * (N : ℝ) + 1) ^ d) ^ 2 = (2 * (N : ℝ) + 1) ^ (2 * d) := by ring
    have h3 : (2 * (N : ℝ) + 1) ^ (2 * d) ≤ (6 * (N : ℝ)) ^ (2 * d) :=
      pow_le_pow_left₀ (by positivity) h1 (2 * d)
    have h4 : (d : ℝ) ≤ 6 * (N : ℝ) := by linarith
    rw [h2, pow_succ]
    exact mul_le_mul h3 h4 (by positivity) (by positivity)
  calc
    (selfRepellingMeasure d d N β γ).real {u : FieldSpace d d N | r < effectiveRadius d d N u}
      ≤ (partitionFunction d d N β γ)⁻¹ *
          (dgffMeasure d d N β).real {u : FieldSpace d d N | r < effectiveRadius d d N u} :=
        selfRepellingMeasure_real_le_inv_mul β hγ.le hmeas_evt
    _ ≤ Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) *
          (((2 * (N : ℝ) + 1) ^ d) ^ 2 * (d : ℝ) * Real.exp (-(r / (d : ℝ)) ^ 2 / (2 * V))) :=
        mul_le_mul hZ_inv hP measureReal_nonneg (Real.exp_pos _).le
    _ = (((2 * (N : ℝ) + 1) ^ d) ^ 2 * (d : ℝ)) *
          (Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) * Real.exp (-(r / (d : ℝ)) ^ 2 / (2 * V))) := by
        ring
    _ ≤ (6 * (N : ℝ)) ^ (2 * d + 1) * Real.exp (-(β + γ) * (N : ℝ)) :=
        mul_le_mul hpoly_le hexp_le (by positivity) (by positivity)

/-- Free-field ($\gamma = 0$) effective radius bound in dimension `d = 2` (`Remark 1.3`):
under `dgffMeasure 2 D N β`, `P_N(R_N ≤ K √(β⁻¹) log N) → 1` as `N → ∞`. -/
theorem dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two {D : ℕ} (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {β : ℝ}, 0 < β →
        Tendsto
          (fun N : ℕ ↦
            (dgffMeasure 2 D N β).real
              {u : FieldSpace 2 D N |
                effectiveRadius 2 D N u ≤
                  K * Real.sqrt β⁻¹ * Real.log (N : ℝ)})
          atTop (nhds 1) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let K : ℝ := Real.sqrt (720 * (D : ℝ) ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K, hK_pos, fun {β} hβ ↦ ?_⟩
  have htail :
      Tendsto
        (fun N : ℕ ↦
          (dgffMeasure 2 D N β).real
            {u : FieldSpace 2 D N |
              K * Real.sqrt β⁻¹ * Real.log (N : ℝ) < effectiveRadius 2 D N u})
        atTop (nhds 0) := by
    have hconst_tendsto :
        Tendsto (fun N : ℕ ↦ (6 ^ 4 * (D : ℝ)) * (N : ℝ)⁻¹) atTop (nhds 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6 ^ 4 * (D : ℝ))
      rw [mul_zero] at h0
      exact h0
    refine tendsto_measureReal_zero_of_eventually_ge_three
      (fun N ↦ dgffMeasure 2 D N β) _ hconst_tendsto fun N hN ↦ ?_
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_natCast hN
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    let r : ℝ := K * Real.sqrt β⁻¹ * Real.log (N : ℝ)
    have hr_pos : 0 < r := by positivity
    let V : ℝ := 72 * β⁻¹ * Real.log (N : ℝ)
    have hV_pos : 0 < V := by positivity
    have hP := dgffMeasure_effectiveRadius_gt_le (d := 2) (D := D) (N := N) hD
      hV_pos hr_pos fun i z w ↦ variance_dgff_increment_le_two_log (by omega) hβ i w z
    have hr_sq : (r / (D : ℝ)) ^ 2 / (2 * V) = 5 * Real.log (N : ℝ) := by
      have hK_sq : K ^ 2 = 720 * (D : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
      have hsqrt_sq : (Real.sqrt β⁻¹) ^ 2 = β⁻¹ := Real.sq_sqrt (by positivity)
      calc
        (r / (D : ℝ)) ^ 2 / (2 * V)
          = (K ^ 2 * (Real.sqrt β⁻¹) ^ 2 * (Real.log (N : ℝ)) ^ 2) /
            ((D : ℝ) ^ 2 * (2 * (72 * β⁻¹ * Real.log (N : ℝ)))) := by
              dsimp [r, V]; ring
        _ = (720 * (D : ℝ) ^ 2 * β⁻¹ * (Real.log (N : ℝ)) ^ 2) /
            ((D : ℝ) ^ 2 * (144 * β⁻¹ * Real.log (N : ℝ))) := by
              rw [hK_sq, hsqrt_sq]; ring
        _ = 5 * Real.log (N : ℝ) := by
              field_simp [hD_pos.ne', hβ.ne', hlog_pos.ne']
              norm_num
    have hexp_eq : Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) = ((N : ℝ) ^ 5)⁻¹ := by
      have hneg : -(r / (D : ℝ)) ^ 2 / (2 * V) = -((5 : ℕ) * Real.log (N : ℝ)) := by
        have : -(r / (D : ℝ)) ^ 2 / (2 * V) = -((r / (D : ℝ)) ^ 2 / (2 * V)) := by ring
        rw [this, hr_sq]
        norm_num
      rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hpoly_le : ((2 * (N : ℝ) + 1) ^ 2) ^ 2 ≤ (6 * (N : ℝ)) ^ 4 := by
      have h1 : 2 * (N : ℝ) + 1 ≤ 6 * (N : ℝ) := by linarith
      have h2 : ((2 * (N : ℝ) + 1) ^ 2) ^ 2 = (2 * (N : ℝ) + 1) ^ 4 := by ring
      rw [h2]
      exact pow_le_pow_left₀ (by positivity) h1 4
    calc
      (dgffMeasure 2 D N β).real {u : FieldSpace 2 D N | r < effectiveRadius 2 D N u}
        ≤ ((2 * (N : ℝ) + 1) ^ 2) ^ 2 * (D : ℝ) * Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) := by
          simpa using hP
      _ = ((2 * (N : ℝ) + 1) ^ 2) ^ 2 * (D : ℝ) * ((N : ℝ) ^ 5)⁻¹ := by rw [hexp_eq]
      _ ≤ (6 * (N : ℝ)) ^ 4 * (D : ℝ) * ((N : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpoly_le hD_pos.le) (by positivity)
      _ = (6 ^ 4 * (D : ℝ)) * (N : ℝ)⁻¹ := by
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          field_simp [hN_ne]
  have hcompl :
      (fun N : ℕ ↦
        (dgffMeasure 2 D N β).real
          {u : FieldSpace 2 D N |
            effectiveRadius 2 D N u ≤
              K * Real.sqrt β⁻¹ * Real.log (N : ℝ)}) =
      fun N : ℕ ↦
        1 - (dgffMeasure 2 D N β).real
          {u : FieldSpace 2 D N |
            K * Real.sqrt β⁻¹ * Real.log (N : ℝ) <
              effectiveRadius 2 D N u} := by
    funext N
    let E : Set (FieldSpace 2 D N) :=
      {u : FieldSpace 2 D N |
        K * Real.sqrt β⁻¹ * Real.log (N : ℝ) < effectiveRadius 2 D N u}
    have hE : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_effectiveRadius 2 D N)
    have hEc :
        {u : FieldSpace 2 D N |
          effectiveRadius 2 D N u ≤
            K * Real.sqrt β⁻¹ * Real.log (N : ℝ)} = Eᶜ := by
      ext u; simp [E]
    rw [hEc]
    have hadd := measureReal_add_measureReal_compl (μ := dgffMeasure 2 D N β) hE
    have huniv : (dgffMeasure 2 D N β).real Set.univ = 1 := by simp [Measure.real]
    linarith
  rw [hcompl]
  simpa using tendsto_const_nhds.sub htail

/-- Free-field ($\gamma = 0$) effective radius bound in dimension `d ≥ 3` (`Remark 1.3`):
under `dgffMeasure d D N β`, `P_N(R_N ≤ K √(β⁻¹) √(log N)) → 1` as `N → ∞`. -/
theorem dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_three {d D : ℕ} (hd : 3 ≤ d)
    (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {β : ℝ}, 0 < β →
        Tendsto
          (fun N : ℕ ↦
            (dgffMeasure d D N β).real
              {u : FieldSpace d D N |
                effectiveRadius d D N u ≤
                  K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ))})
          atTop (nhds 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  set C₂ : ℝ := 2 ^ d * (d : ℝ) * 3 ^ (d - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  let K : ℝ := Real.sqrt (2 * (D : ℝ) ^ 2 * C₂ * (2 * (d : ℝ) + 2))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K, hK_pos, fun {β} hβ ↦ ?_⟩
  have htail :
      Tendsto
        (fun N : ℕ ↦
          (dgffMeasure d D N β).real
            {u : FieldSpace d D N |
              K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ)) < effectiveRadius d D N u})
        atTop (nhds 0) := by
    have hconst_tendsto :
        Tendsto (fun N : ℕ ↦ (6 ^ (2 * d) * (D : ℝ)) * (N : ℝ)⁻¹) atTop (nhds 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6 ^ (2 * d) * (D : ℝ))
      rw [mul_zero] at h0
      exact h0
    refine tendsto_measureReal_zero_of_eventually_ge_three
      (fun N ↦ dgffMeasure d D N β) _ hconst_tendsto fun N hN ↦ ?_
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_natCast hN
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    let r : ℝ := K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ))
    have hr_pos : 0 < r := by positivity
    let V : ℝ := C₂ * β⁻¹
    have hV_pos : 0 < V := by positivity
    have hP := dgffMeasure_effectiveRadius_gt_le (d := d) (D := D) (N := N) hD
      hV_pos hr_pos fun i z w ↦ variance_dgff_increment_le_three hd (by omega) hβ i w z
    have hr_sq : (r / (D : ℝ)) ^ 2 / (2 * V) = (2 * (d : ℝ) + 2) * Real.log (N : ℝ) := by
      have hK_sq : K ^ 2 = 2 * (D : ℝ) ^ 2 * C₂ * (2 * (d : ℝ) + 2) := Real.sq_sqrt (by positivity)
      have hsqrt_sq : (Real.sqrt β⁻¹) ^ 2 = β⁻¹ := Real.sq_sqrt (by positivity)
      have hlog_sq : (Real.sqrt (Real.log (N : ℝ))) ^ 2 = Real.log (N : ℝ) :=
        Real.sq_sqrt hlog_pos.le
      calc
        (r / (D : ℝ)) ^ 2 / (2 * V)
          = (K ^ 2 * (Real.sqrt β⁻¹) ^ 2 * (Real.sqrt (Real.log (N : ℝ))) ^ 2) /
            ((D : ℝ) ^ 2 * (2 * (C₂ * β⁻¹))) := by
              dsimp [r, V]; ring
        _ = (2 * (D : ℝ) ^ 2 * C₂ * (2 * (d : ℝ) + 2) * β⁻¹ * Real.log (N : ℝ)) /
            ((D : ℝ) ^ 2 * (2 * (C₂ * β⁻¹))) := by
              rw [hK_sq, hsqrt_sq, hlog_sq]
        _ = (2 * (d : ℝ) + 2) * Real.log (N : ℝ) := by
              field_simp [hD_pos.ne', hC₂_pos.ne', hβ.ne']
    have hexp_eq :
        Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) = ((N : ℝ) ^ (2 * d + 2))⁻¹ := by
      have hneg : -(r / (D : ℝ)) ^ 2 / (2 * V) = -(((2 * d + 2 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
        have : -(r / (D : ℝ)) ^ 2 / (2 * V) = -((r / (D : ℝ)) ^ 2 / (2 * V)) := by ring
        rw [this, hr_sq]
        push_cast
        ring
      rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hpoly_le : ((2 * (N : ℝ) + 1) ^ d) ^ 2 ≤ (6 * (N : ℝ)) ^ (2 * d) := by
      have h1 : 2 * (N : ℝ) + 1 ≤ 6 * (N : ℝ) := by linarith
      have h2 : ((2 * (N : ℝ) + 1) ^ d) ^ 2 = (2 * (N : ℝ) + 1) ^ (2 * d) := by ring
      rw [h2]
      exact pow_le_pow_left₀ (by positivity) h1 (2 * d)
    calc
      (dgffMeasure d D N β).real {u : FieldSpace d D N | r < effectiveRadius d D N u}
        ≤ ((2 * (N : ℝ) + 1) ^ d) ^ 2 * (D : ℝ) * Real.exp (-(r / (D : ℝ)) ^ 2 / (2 * V)) := hP
      _ = ((2 * (N : ℝ) + 1) ^ d) ^ 2 * (D : ℝ) * ((N : ℝ) ^ (2 * d + 2))⁻¹ := by rw [hexp_eq]
      _ ≤ (6 * (N : ℝ)) ^ (2 * d) * (D : ℝ) * ((N : ℝ) ^ (2 * d + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpoly_le hD_pos.le) (by positivity)
      _ = ((6 ^ (2 * d) * (D : ℝ)) * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ := by
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          have hpow : (N : ℝ) ^ (2 * d + 2) = (N : ℝ) ^ (2 * d) * ((N : ℝ) * (N : ℝ)) := by ring
          rw [mul_pow, hpow]
          field_simp [hN_ne]
      _ ≤ ((6 ^ (2 * d) * (D : ℝ)) * (N : ℝ)⁻¹) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = (6 ^ (2 * d) * (D : ℝ)) * (N : ℝ)⁻¹ := mul_one _
  have hcompl :
      (fun N : ℕ ↦
        (dgffMeasure d D N β).real
          {u : FieldSpace d D N |
            effectiveRadius d D N u ≤
              K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ))}) =
      fun N : ℕ ↦
        1 - (dgffMeasure d D N β).real
          {u : FieldSpace d D N |
            K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ)) <
              effectiveRadius d D N u} := by
    funext N
    let E : Set (FieldSpace d D N) :=
      {u : FieldSpace d D N |
        K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ)) < effectiveRadius d D N u}
    have hE : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_effectiveRadius d D N)
    have hEc :
        {u : FieldSpace d D N |
          effectiveRadius d D N u ≤
            K * Real.sqrt β⁻¹ * Real.sqrt (Real.log (N : ℝ))} = Eᶜ := by
      ext u; simp [E]
    rw [hEc]
    have hadd := measureReal_add_measureReal_compl (μ := dgffMeasure d D N β) hE
    have huniv : (dgffMeasure d D N β).real Set.univ = 1 := by simp [Measure.real]
    linarith
  rw [hcompl]
  simpa using tendsto_const_nhds.sub htail

/-- Unified free-field ($\gamma = 0$) effective radius bound for any dimension `d ≥ 2`
(`Remark 1.3`): under `dgffMeasure d D N β`, `P_N(R_N ≤ K √(β⁻¹) log N) → 1` as `N → ∞`. -/
theorem dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero {d D : ℕ} (hd : 2 ≤ d)
    (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {β : ℝ}, 0 < β →
        Tendsto
          (fun N : ℕ ↦
            (dgffMeasure d D N β).real
              {u : FieldSpace d D N |
                effectiveRadius d D N u ≤ K * Real.sqrt β⁻¹ * Real.log (N : ℝ)})
          atTop (nhds 1) := by
  by_cases hd2 : d = 2
  · subst hd2
    exact dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two hD
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨K, hK, h3⟩ := dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_three hd3 hD
    refine ⟨K, hK, fun {β} hβ ↦ ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h3 hβ) tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_natCast hN
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    refine measureReal_mono fun u hu ↦ ?_
    have hcoeff : 0 ≤ K * Real.sqrt β⁻¹ := by positivity
    exact hu.trans (mul_le_mul_of_nonneg_left hsqrt_le hcoeff)

end LargeDistanceTail

/-! ### 2. Small-Distance Tail Estimates (Section 6) -/

section SmallDistanceTail

/-- Deterministic local-time $L^2$ lower bound (eq. (6.4)): if `effectiveRadius d d N u < R`
with `0 < R` and `1 ≤ d, N`, then all unit hypercubes `[u(x) - 1/2, u(x) + 1/2]` lie inside the
hypercube of side `2 R + 1` centered at `u(0)`, so Cauchy-Schwarz gives
`∫ y, ℓ_N(y, u)^2 dy ≥ (4/3)^d N^{2d} / (R ∨ 1)^d`. -/
theorem integral_localTime_sq_ge_of_effectiveRadius_lt {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {u : FieldSpace d d N} (hu : effectiveRadius d d N u < R) :
    ((4 / 3 : ℝ) ^ d) * (N : ℝ) ^ (2 * d) / (max R 1) ^ d ≤
      ∫ y : EuclideanSpace ℝ (Fin d), localTime d d N y u ^ 2 := by
  have _ := hd
  let x₀ : CubePoint d N := ⟨fun _ ↦ 0, by
    simp only [cube_def, Fintype.mem_piFinset, cube1D_def, Finset.mem_Icc]
    intro _; constructor <;> omega⟩
  let y₀ : EuclideanSpace ℝ (Fin d) := u x₀
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, y₀.ofLp i - (R + 1 / 2) ≤ z.ofLp i ∧ z.ofLp i ≤ y₀.ofLp i + (R + 1 / 2)}
  have hB_pre :
      B = WithLp.ofLp ⁻¹' Set.Icc (fun i : Fin d ↦ y₀.ofLp i - (R + 1 / 2))
        (fun i : Fin d ↦ y₀.ofLp i + (R + 1 / 2)) := by
    ext z
    simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  have hB_meas : MeasurableSet B := by
    rw [hB_pre]
    exact measurableSet_Icc.preimage
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).measurable
  have hB_vol_enn :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))) B =
        ENNReal.ofReal ((2 * R + 1) ^ d) := by
    have hmp := PiLp.volume_preserving_toLp (ι := Fin d)
    have hpre2 :
        (WithLp.toLp 2) ⁻¹' B =
          Set.Icc (fun i : Fin d ↦ y₀.ofLp i - (R + 1 / 2))
            (fun i : Fin d ↦ y₀.ofLp i + (R + 1 / 2)) := by
      rw [hB_pre]; ext p; simp
    calc
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))) B
        = (MeasureTheory.volume : Measure (Fin d → ℝ)) ((WithLp.toLp 2) ⁻¹' B) :=
          (hmp.measure_preimage hB_meas.nullMeasurableSet).symm
      _ = (MeasureTheory.volume : Measure (Fin d → ℝ))
            (Set.Icc (fun i : Fin d ↦ y₀.ofLp i - (R + 1 / 2))
              (fun i : Fin d ↦ y₀.ofLp i + (R + 1 / 2))) := by rw [hpre2]
      _ = ∏ _i : Fin d, ENNReal.ofReal (2 * R + 1) := by
          rw [Real.volume_Icc_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 1; ring
      _ = ENNReal.ofReal ((2 * R + 1) ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
  have hB_vol :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).real B = (2 * R + 1) ^ d := by
    rw [Measure.real, hB_vol_enn, ENNReal.toReal_ofReal (by positivity)]
  have hB_fin : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))) B < ⊤ := by
    rw [hB_vol_enn]; exact ENNReal.ofReal_lt_top
  have : Fact ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))) B < ⊤) := ⟨hB_fin⟩
  have hsub_B : ∀ x : CubePoint d N, unitBox d (u x) ⊆ B := by
    intro x z hz i
    obtain ⟨hz1, hz2⟩ := hz i
    have hcoord := abs_coord_sub_le_effectiveRadius d d N u i x₀ x
    have hbound := abs_le.mp (hcoord.trans hu.le)
    constructor <;> linarith [hbound.1, hbound.2]
  have hint_B :
      (∫ y in B, localTime d d N y u) = (2 * (N : ℝ) + 1) ^ d := by
    have hfn :
        (fun y : EuclideanSpace ℝ (Fin d) ↦ localTime d d N y u) =
          fun y ↦ ∑ x : CubePoint d N, (unitBox d (u x)).indicator (fun _ ↦ (1 : ℝ)) y := by
      funext y
      rw [localTime_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsymm : y ∈ unitBox d (u x) ↔ u x ∈ unitBox d y := by
        simp only [unitBox_def, Set.mem_ofPred_eq]
        exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
               fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩
      by_cases hy : y ∈ unitBox d (u x)
      · have hx : u x ∈ unitBox d y := hsymm.mp hy
        simp [hy, hx]
      · have hx : u x ∉ unitBox d y := fun h ↦ hy (hsymm.mpr h)
        simp [hy, hx]
    rw [hfn]
    have hterm : ∀ x : CubePoint d N,
        (∫ y in B, (unitBox d (u x)).indicator (fun _ ↦ (1 : ℝ)) y) = 1 := by
      intro x
      rw [setIntegral_indicator (measurableSet_unitBox d (u x)),
        Set.inter_eq_right.mpr (hsub_B x), setIntegral_const,
        volume_real_unitBox, smul_eq_mul, mul_one]
    have hint_term : ∀ x : CubePoint d N,
        IntegrableOn (fun y ↦ (unitBox d (u x)).indicator (fun _ ↦ (1 : ℝ)) y)
          B MeasureTheory.volume :=
      fun x ↦ (integrableOn_const (hs := hB_fin.ne)).indicator (measurableSet_unitBox d (u x))
    have hsum_eq :
        ∀ s : Finset (CubePoint d N),
          (∫ y in B, ∑ x ∈ s, (unitBox d (u x)).indicator (fun _ ↦ (1 : ℝ)) y) =
            ∑ x ∈ s, (1 : ℝ) := by
      intro s
      refine Finset.induction_on s (by simp) fun x t hx ih ↦ ?_
      simp only [Finset.sum_insert hx]
      have hint_t :
          IntegrableOn (fun y ↦ ∑ x' ∈ t, (unitBox d (u x')).indicator (fun _ ↦ (1 : ℝ)) y)
            B MeasureTheory.volume :=
        Finset.induction_on t integrableOn_zero fun x' t' hx' iht' ↦ by
          simp only [Finset.sum_insert hx']
          exact (hint_term x').add iht'
      rw [integral_add (hint_term x) hint_t, hterm x, ih]
    rw [hsum_eq Finset.univ]
    simp only [Finset.sum_const, Finset.card_univ, card_cubePoint, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  let V : ℝ := (2 * R + 1) ^ d
  have hV_pos : 0 < V := by positivity
  let c : ℝ := (2 * (N : ℝ) + 1) ^ d / V
  have hcs :
      ((2 * (N : ℝ) + 1) ^ d) ^ 2 / V ≤ ∫ y in B, localTime d d N y u ^ 2 := by
    have hnonneg :
        0 ≤ ∫ y in B, (localTime d d N y u - c) ^ 2 :=
      setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
    have hint1 : IntegrableOn (fun y ↦ localTime d d N y u ^ 2) B MeasureTheory.volume :=
      (integrable_localTime_sq d d N u).integrableOn
    have hint2 : IntegrableOn (fun y ↦ 2 * c * localTime d d N y u) B MeasureTheory.volume :=
      ((integrable_localTime d d N u).const_mul (2 * c)).integrableOn
    have hint12 :
        IntegrableOn (fun y ↦ localTime d d N y u ^ 2 - 2 * c * localTime d d N y u)
          B MeasureTheory.volume :=
      hint1.sub hint2
    have hint3 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c ^ 2) B MeasureTheory.volume :=
      integrableOn_const
    have hexp :
        (∫ y in B, (localTime d d N y u - c) ^ 2) =
          (∫ y in B, localTime d d N y u ^ 2) -
            2 * c * (∫ y in B, localTime d d N y u) + c ^ 2 * V := by
      have hrew :
          (fun y : EuclideanSpace ℝ (Fin d) ↦ (localTime d d N y u - c) ^ 2) =
            fun y ↦ (localTime d d N y u ^ 2 - 2 * c * localTime d d N y u) + c ^ 2 := by
        funext y; ring
      rw [hrew,
        integral_add hint12 hint3,
        integral_sub hint1 hint2,
        integral_const_mul, setIntegral_const, hB_vol, smul_eq_mul]
      dsimp [V]
      ring
    rw [hexp, hint_B] at hnonneg
    have hsimp :
        2 * c * (2 * (N : ℝ) + 1) ^ d - c ^ 2 * V = ((2 * (N : ℝ) + 1) ^ d) ^ 2 / V := by
      dsimp [c]
      field_simp [hV_pos.ne']
      ring
    linarith
  have hfull :
      (∫ y in B, localTime d d N y u ^ 2) ≤
        ∫ y : EuclideanSpace ℝ (Fin d), localTime d d N y u ^ 2 :=
    setIntegral_le_integral (integrable_localTime_sq d d N u)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnum : (4 : ℝ) ^ d * (N : ℝ) ^ (2 * d) ≤ ((2 * (N : ℝ) + 1) ^ d) ^ 2 := by
    have hbase : 2 * (N : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith
    have hpow : (2 * (N : ℝ)) ^ d ≤ (2 * (N : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) hbase d
    have hsq : ((2 * (N : ℝ)) ^ d) ^ 2 ≤ ((2 * (N : ℝ) + 1) ^ d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    have h4pow : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have heq4 : ((2 * (N : ℝ)) ^ d) ^ 2 = (4 : ℝ) ^ d * (N : ℝ) ^ (2 * d) := by
      rw [mul_pow, mul_pow, h4pow, ← pow_mul, mul_comm d 2]
    linarith
  have hden : V ≤ (3 : ℝ) ^ d * (max R 1) ^ d := by
    have hbase : 2 * R + 1 ≤ 3 * max R 1 := by
      have h1 : R ≤ max R 1 := le_max_left R 1
      have h2 : 1 ≤ max R 1 := le_max_right R 1
      linarith
    calc
      V = (2 * R + 1) ^ d := rfl
      _ ≤ (3 * max R 1) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (3 : ℝ) ^ d * (max R 1) ^ d := by rw [mul_pow]
  have hfrac :
      ((4 / 3 : ℝ) ^ d) * (N : ℝ) ^ (2 * d) / (max R 1) ^ d ≤
        ((2 * (N : ℝ) + 1) ^ d) ^ 2 / V := by
    have hrew :
        ((4 / 3 : ℝ) ^ d) * (N : ℝ) ^ (2 * d) / (max R 1) ^ d =
          ((4 : ℝ) ^ d * (N : ℝ) ^ (2 * d)) / ((3 : ℝ) ^ d * (max R 1) ^ d) := by
      rw [div_pow]; ring
    rw [hrew]
    exact div_le_div₀ (by positivity) hnum hV_pos hden
  exact hfrac.trans (hcs.trans hfull)

/-- Small-distance tail convergence in dimension `d = 2` (Section 6):
there exists `ε₀ > 0` independent of `β, γ, N` such that for all `β > 0, γ > 0`,
`Q_N(R_N < ε₀ √(γ/(β+γ)) N (log N)^{-1/2}) → 0` as `N → ∞`. -/
theorem selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_two :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure 2 2 N β γ).real
              {u : FieldSpace 2 2 N |
                effectiveRadius 2 2 N u <
                  ε₀ * Real.sqrt (γ / (β + γ)) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)})
          atTop (nhds 0) := by
  obtain ⟨C_Z, hC_Z, hZ⟩ := log_partitionFunction_ge_two
  let ε₀ : ℝ := Real.sqrt ((4 / 3 : ℝ) ^ 2 / (C_Z + 1))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨ε₀, hε₀_pos, fun {β γ} hβ hγ ↦ ?_⟩
  have hbg_pos : 0 < β + γ := by linarith
  have hexp_tendsto : Tendsto (fun N : ℕ ↦ Real.exp (-(β + γ) * (N : ℝ))) atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hbg_pos)
    have h2 : (fun N : ℕ ↦ Real.exp (-(β + γ) * (N : ℝ))) =
        (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun N : ℕ ↦ (β + γ) * (N : ℝ)) := by
      funext N; simp only [Function.comp_apply]; congr 1; ring
    rwa [h2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  let c₀ : ℝ := ε₀ * Real.sqrt (γ / (β + γ))
  have hc₀_pos : 0 < c₀ := by positivity
  let N₀ : ℕ := 3 + ⌈(c₀⁻¹) ^ 2⌉₊
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by
    have : 3 ≤ N := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_natCast (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  let R : ℝ := c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 1 ≤ R := by
    have hceil : (c₀⁻¹) ^ 2 ≤ (N : ℝ) := by
      have h1 : (c₀⁻¹) ^ 2 ≤ (⌈(c₀⁻¹) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(c₀⁻¹) ^ 2⌉₊ : ℝ) ≤ (N : ℝ) := by
        have : ⌈(c₀⁻¹) ^ 2⌉₊ ≤ N := by omega
        exact_mod_cast this
      linarith
    have hsqrt_N : c₀⁻¹ ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c₀⁻¹)]
      exact Real.sqrt_le_sqrt hceil
    have hrpow_ge : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le_N (by norm_num)
    have hN_rpow : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
    calc
      (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
      _ ≤ c₀ * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hsqrt_N hc₀_pos.le
      _ = c₀ * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [hN_rpow]
      _ ≤ c₀ * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_ge hN_pos.le) hc₀_pos.le
      _ = R := by dsimp [R]; ring
  let E : Set (FieldSpace 2 2 N) := {u : FieldSpace 2 2 N | effectiveRadius 2 2 N u < R}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_effectiveRadius 2 2 N) measurable_const
  have hε₀_sq : ε₀ ^ 2 = (4 / 3 : ℝ) ^ 2 / (C_Z + 1) := Real.sq_sqrt (by positivity)
  have hlower_on_E :
      ∀ u ∈ E,
        (C_Z + 1) * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
          γ * ∫ y : EuclideanSpace ℝ (Fin 2), localTime 2 2 N y u ^ 2 := by
    intro u hu
    have hlt := integral_localTime_sq_ge_of_effectiveRadius_lt (by norm_num) (by omega) hR_pos hu
    have hmax : max R 1 = R := max_eq_left hR_ge1
    rw [hmax] at hlt
    have hR_sq_eq :
        R ^ 2 = ε₀ ^ 2 * (γ / (β + γ)) * (N : ℝ) ^ 2 * (Real.log (N : ℝ))⁻¹ := by
      have hsqrt_sq : (Real.sqrt (γ / (β + γ))) ^ 2 = γ / (β + γ) :=
        Real.sq_sqrt (by positivity)
      have hrpow_sq :
          ((Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ 2 = (Real.log (N : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)) 2,
          ← Real.rpow_mul hlog_pos.le]
        norm_num
        exact Real.rpow_neg_one (Real.log (N : ℝ))
      calc
        R ^ 2 = ε₀ ^ 2 * (Real.sqrt (γ / (β + γ))) ^ 2 * (N : ℝ) ^ 2 *
            ((Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ 2 := by dsimp [R, c₀]; ring
        _ = ε₀ ^ 2 * (γ / (β + γ)) * (N : ℝ) ^ 2 * (Real.log (N : ℝ))⁻¹ := by
            rw [hsqrt_sq, hrpow_sq]
    have hdiv_eq :
        ((4 / 3 : ℝ) ^ 2) * (N : ℝ) ^ 4 / R ^ 2 =
          (C_Z + 1) * ((β + γ) / γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      rw [hR_sq_eq, hε₀_sq]
      field_simp [hγ.ne', hbg_pos.ne', hlog_pos.ne', hN_pos.ne']
    rw [hdiv_eq] at hlt
    calc
      (C_Z + 1) * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)
        = γ * ((C_Z + 1) * ((β + γ) / γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
            field_simp [hγ.ne']
      _ ≤ γ * ∫ y : EuclideanSpace ℝ (Fin 2), localTime 2 2 N y u ^ 2 :=
            mul_le_mul_of_nonneg_left hlt hγ.le
  let M_exp : ℝ := (C_Z + 1) * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)
  have hZ_inv :
      (partitionFunction 2 2 N β γ)⁻¹ ≤
        Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
    have hlogZ := hZ N (by omega) hβ hγ.le
    have hZ_pos := partitionFunction_pos (d := 2) (D := 2) (N := N) β hγ.le
    rw [← Real.exp_log hZ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_weight :
      (∫ u in E, selfRepellingWeight 2 2 N γ u ∂(dgffMeasure 2 2 N β)) ≤
        Real.exp (-M_exp) := by
    have hint_on :
        IntegrableOn (selfRepellingWeight 2 2 N γ) E (dgffMeasure 2 2 N β) :=
      (Integrable.of_mem_Icc (0 : ℝ) 1 (measurable_selfRepellingWeight 2 2 N γ).aemeasurable
        (Eventually.of_forall fun u ↦
          ⟨(selfRepellingWeight_pos 2 2 N γ u).le,
            selfRepellingWeight_le_one hγ.le u⟩)).integrableOn
    calc
      (∫ u in E, selfRepellingWeight 2 2 N γ u ∂(dgffMeasure 2 2 N β))
        ≤ ∫ _u in E, Real.exp (-M_exp) ∂(dgffMeasure 2 2 N β) := by
            refine setIntegral_mono_on hint_on (integrableOn_const (hs := by simp)) hE_meas ?_
            intro u hu
            rw [selfRepellingWeight_def]
            exact Real.exp_le_exp.mpr (by linarith [hlower_on_E u hu])
      _ = Real.exp (-M_exp) * (dgffMeasure 2 2 N β).real E := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Real.exp (-M_exp) * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_pos _).le
      _ = Real.exp (-M_exp) := mul_one _
  have hQ_real :
      (selfRepellingMeasure 2 2 N β γ).real E =
        (partitionFunction 2 2 N β γ)⁻¹ *
          ∫ u in E, selfRepellingWeight 2 2 N γ u ∂(dgffMeasure 2 2 N β) := by
    rw [Measure.real, selfRepellingMeasure_apply_eq β hγ.le hE_meas,
      ENNReal.toReal_ofReal (mul_nonneg
        (inv_nonneg.mpr (partitionFunction_pos (d := 2) (D := 2) (N := N) β hγ.le).le)
        (setIntegral_nonneg hE_meas fun u _ ↦ (selfRepellingWeight_pos 2 2 N γ u).le))]
  calc
    (selfRepellingMeasure 2 2 N β γ).real E
      = (partitionFunction 2 2 N β γ)⁻¹ *
          ∫ u in E, selfRepellingWeight 2 2 N γ u ∂(dgffMeasure 2 2 N β) := hQ_real
    _ ≤ Real.exp (C_Z * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) * Real.exp (-M_exp) :=
        mul_le_mul hZ_inv hint_weight
          (setIntegral_nonneg hE_meas fun u _ ↦ (selfRepellingWeight_pos 2 2 N γ u).le)
          (Real.exp_pos _).le
    _ = Real.exp (-(β + γ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [M_exp]
        ring
    _ ≤ Real.exp (-(β + γ) * (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ) := by nlinarith
        nlinarith

/-- Small-distance tail convergence in dimension `d ≥ 3` (Section 6):
there exists `ε₀ > 0` independent of `β, γ, N` such that for all `β > 0, γ > 0`,
`Q_N(R_N < ε₀ (γ/(β+γ))^{1/d} N) → 0` as `N → ∞`. -/
theorem selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure d d N β γ).real
              {u : FieldSpace d d N |
                effectiveRadius d d N u <
                  ε₀ * (γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ)})
          atTop (nhds 0) := by
  obtain ⟨C_Z, hC_Z, hZ⟩ := log_partitionFunction_ge_three hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let ε₀ : ℝ := (((4 / 3 : ℝ) ^ d) / (C_Z + 1)) ^ ((1 : ℝ) / (d : ℝ))
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨ε₀, hε₀_pos, fun {β γ} hβ hγ ↦ ?_⟩
  have hbg_pos : 0 < β + γ := by linarith
  have hexp_tendsto : Tendsto (fun N : ℕ ↦ Real.exp (-(β + γ) * (N : ℝ))) atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hbg_pos)
    have h2 : (fun N : ℕ ↦ Real.exp (-(β + γ) * (N : ℝ))) =
        (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun N : ℕ ↦ (β + γ) * (N : ℝ)) := by
      funext N; simp only [Function.comp_apply]; congr 1; ring
    rwa [h2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  let c₀ : ℝ := ε₀ * (γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let N₀ : ℕ := 3 + ⌈c₀⁻¹⌉₊
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let R : ℝ := c₀ * (N : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 1 ≤ R := by
    have hceil : c₀⁻¹ ≤ (N : ℝ) := by
      have h1 : c₀⁻¹ ≤ (⌈c₀⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈c₀⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by
        have : ⌈c₀⁻¹⌉₊ ≤ N := by omega
        exact_mod_cast this
      linarith
    calc
      (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
      _ ≤ c₀ * (N : ℝ) := mul_le_mul_of_nonneg_left hceil hc₀_pos.le
  let E : Set (FieldSpace d d N) := {u : FieldSpace d d N | effectiveRadius d d N u < R}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_effectiveRadius d d N) measurable_const
  have hε₀_pow : ε₀ ^ d = ((4 / 3 : ℝ) ^ d) / (C_Z + 1) := by
    dsimp [ε₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp [hd_ne]
  have hratio_pow : ((γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ))) ^ d = γ / (β + γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp [hd_ne]
  have hlower_on_E :
      ∀ u ∈ E,
        (C_Z + 1) * (β + γ) * (N : ℝ) ^ d ≤
          γ * ∫ y : EuclideanSpace ℝ (Fin d), localTime d d N y u ^ 2 := by
    intro u hu
    have hlt := integral_localTime_sq_ge_of_effectiveRadius_lt (by omega) (by omega) hR_pos hu
    rw [max_eq_left hR_ge1] at hlt
    have hR_pow_eq : R ^ d = ε₀ ^ d * (γ / (β + γ)) * (N : ℝ) ^ d := by
      calc
        R ^ d = ε₀ ^ d * (((γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ))) ^ d) * (N : ℝ) ^ d := by
          dsimp [R, c₀]; ring
        _ = ε₀ ^ d * (γ / (β + γ)) * (N : ℝ) ^ d := by rw [hratio_pow]
    have hdiv_eq :
        ((4 / 3 : ℝ) ^ d) * (N : ℝ) ^ (2 * d) / R ^ d =
          (C_Z + 1) * ((β + γ) / γ) * (N : ℝ) ^ d := by
      rw [hR_pow_eq, hε₀_pow]
      have hN2d : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ d * (N : ℝ) ^ d := by ring
      rw [hN2d]
      field_simp [hγ.ne', hbg_pos.ne', hN_pos.ne']
    rw [hdiv_eq] at hlt
    calc
      (C_Z + 1) * (β + γ) * (N : ℝ) ^ d
        = γ * ((C_Z + 1) * ((β + γ) / γ) * (N : ℝ) ^ d) := by field_simp [hγ.ne']
      _ ≤ γ * ∫ y : EuclideanSpace ℝ (Fin d), localTime d d N y u ^ 2 :=
            mul_le_mul_of_nonneg_left hlt hγ.le
  let M_exp : ℝ := (C_Z + 1) * (β + γ) * (N : ℝ) ^ d
  have hZ_inv :
      (partitionFunction d d N β γ)⁻¹ ≤ Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) := by
    have hlogZ := hZ N (by omega) hβ hγ.le
    have hZ_pos := partitionFunction_pos (d := d) (D := d) (N := N) β hγ.le
    rw [← Real.exp_log hZ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_weight :
      (∫ u in E, selfRepellingWeight d d N γ u ∂(dgffMeasure d d N β)) ≤
        Real.exp (-M_exp) := by
    have hint_on :
        IntegrableOn (selfRepellingWeight d d N γ) E (dgffMeasure d d N β) :=
      (Integrable.of_mem_Icc (0 : ℝ) 1 (measurable_selfRepellingWeight d d N γ).aemeasurable
        (Eventually.of_forall fun u ↦
          ⟨(selfRepellingWeight_pos d d N γ u).le,
            selfRepellingWeight_le_one hγ.le u⟩)).integrableOn
    calc
      (∫ u in E, selfRepellingWeight d d N γ u ∂(dgffMeasure d d N β))
        ≤ ∫ _u in E, Real.exp (-M_exp) ∂(dgffMeasure d d N β) := by
            refine setIntegral_mono_on hint_on (integrableOn_const (hs := by simp)) hE_meas ?_
            intro u hu
            rw [selfRepellingWeight_def]
            exact Real.exp_le_exp.mpr (by linarith [hlower_on_E u hu])
      _ = Real.exp (-M_exp) * (dgffMeasure d d N β).real E := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Real.exp (-M_exp) * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_pos _).le
      _ = Real.exp (-M_exp) := mul_one _
  have hQ_real :
      (selfRepellingMeasure d d N β γ).real E =
        (partitionFunction d d N β γ)⁻¹ *
          ∫ u in E, selfRepellingWeight d d N γ u ∂(dgffMeasure d d N β) := by
    rw [Measure.real, selfRepellingMeasure_apply_eq β hγ.le hE_meas,
      ENNReal.toReal_ofReal (mul_nonneg
        (inv_nonneg.mpr (partitionFunction_pos (d := d) (D := d) (N := N) β hγ.le).le)
        (setIntegral_nonneg hE_meas fun u _ ↦ (selfRepellingWeight_pos d d N γ u).le))]
  calc
    (selfRepellingMeasure d d N β γ).real E
      = (partitionFunction d d N β γ)⁻¹ *
          ∫ u in E, selfRepellingWeight d d N γ u ∂(dgffMeasure d d N β) := hQ_real
    _ ≤ Real.exp (C_Z * (β + γ) * (N : ℝ) ^ d) * Real.exp (-M_exp) :=
        mul_le_mul hZ_inv hint_weight
          (setIntegral_nonneg hE_meas fun u _ ↦ (selfRepellingWeight_pos d d N γ u).le)
          (Real.exp_pos _).le
    _ = Real.exp (-(β + γ) * (N : ℝ) ^ d) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [M_exp]
        ring
    _ ≤ Real.exp (-(β + γ) * (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hN_le_Nd : (N : ℝ) ≤ (N : ℝ) ^ d := le_self_pow₀ hN_ge1 (by omega)
        nlinarith

end SmallDistanceTail

/-! ### 3. Main Scaling Theorem (Theorem 1.1) -/

section MainTheorem

/-- Helper combining upper and lower tail convergence into two-sided interval probability
convergence to `1` under any probability measure `μ`. -/
private lemma tendsto_measureReal_Icc_one_of_tails {α : ℕ → Type*}
    [∀ N, MeasurableSpace (α N)] (μ : ∀ N, Measure (α N))
    [∀ N, IsProbabilityMeasure (μ N)] (R : ∀ N, α N → ℝ) (hR : ∀ N, Measurable (R N))
    (lo hi : ℕ → ℝ)
    (hlo : Tendsto (fun N ↦ (μ N).real {u | R N u < lo N}) atTop (nhds 0))
    (hhi : Tendsto (fun N ↦ (μ N).real {u | hi N < R N u}) atTop (nhds 0)) :
    Tendsto (fun N ↦ (μ N).real {u | lo N ≤ R N u ∧ R N u ≤ hi N}) atTop (nhds 1) := by
  have hsum :
      Tendsto
        (fun N ↦
          1 - ((μ N).real {u | R N u < lo N} + (μ N).real {u | hi N < R N u}))
        atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hlo.add hhi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards with N
  let A : Set (α N) := {u | lo N ≤ R N u ∧ R N u ≤ hi N}
  let B₁ : Set (α N) := {u | R N u < lo N}
  let B₂ : Set (α N) := {u | hi N < R N u}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (hR N)).inter (measurableSet_le (hR N) measurable_const)
  have hAc : Aᶜ = B₁ ∪ B₂ := by
    ext u
    simp only [A, B₁, B₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, Set.mem_union]
  have hadd := measureReal_add_measureReal_compl (μ := μ N) hA_meas
  have huniv : (μ N).real Set.univ = 1 := by simp [Measure.real]
  have hunion : (μ N).real (B₁ ∪ B₂) ≤ (μ N).real B₁ + (μ N).real B₂ :=
    measureReal_union_le B₁ B₂
  rw [hAc] at hadd
  linarith

/-- Theorem 1.1(i) (`d = 2`, `D = 2`): there exist constants `ε₀, K₀ > 0` independent
of `β, γ, N` such that for all `β > 0, γ > 0`,
`lim_{N → ∞} Q_N(ε₀ (γ/(β+γ))^{1/2} N (log N)^{-1/2} ≤ R_N ≤`
`K₀ ((β+γ)/β)^{1/2} N (log N)^{3/2}) = 1`. -/
theorem theorem_main_two :
    ∃ ε₀ K₀ : ℝ, 0 < ε₀ ∧ 0 < K₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure 2 2 N β γ).real
              {u : FieldSpace 2 2 N |
                ε₀ * Real.sqrt (γ / (β + γ)) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ effectiveRadius 2 2 N u ∧
                  effectiveRadius 2 2 N u ≤
                    K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) *
                      (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)})
          atTop (nhds 1) := by
  obtain ⟨ε₀, hε₀, hlo⟩ := selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_two
  obtain ⟨K₀, hK₀, hhi⟩ := selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_two
  refine ⟨ε₀, K₀, hε₀, hK₀, fun {β γ} hβ hγ ↦ ?_⟩
  have : ∀ N : ℕ, IsProbabilityMeasure (selfRepellingMeasure 2 2 N β γ) := fun N ↦
    isProbabilityMeasure_selfRepellingMeasure β hγ.le
  exact tendsto_measureReal_Icc_one_of_tails
    (fun N ↦ selfRepellingMeasure 2 2 N β γ)
    (fun N u ↦ effectiveRadius 2 2 N u)
    (fun N ↦ measurable_effectiveRadius 2 2 N)
    _ _ (hlo hβ hγ) (hhi hβ hγ)

/-- Theorem 1.1(ii) (`d ≥ 3`, `D = d`): there exist constants `ε₀, K₀ > 0` independent
of `β, γ, N` such that for all `β > 0, γ > 0`,
`lim_{N → ∞} Q_N(ε₀ (γ/(β+γ))^{1/d} N ≤ R_N ≤ K₀ ((β+γ)/β)^{1/2} N^{d/2}) = 1`. -/
theorem theorem_main_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ ε₀ K₀ : ℝ, 0 < ε₀ ∧ 0 < K₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        Tendsto
          (fun N : ℕ ↦
            (selfRepellingMeasure d d N β γ).real
              {u : FieldSpace d d N |
                ε₀ * (γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ) ≤
                    effectiveRadius d d N u ∧
                  effectiveRadius d d N u ≤
                    K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) ^ ((d : ℝ) / 2)})
          atTop (nhds 1) := by
  obtain ⟨ε₀, hε₀, hlo⟩ := selfRepellingMeasure_effectiveRadius_lt_tendsto_zero_three hd
  obtain ⟨K₀, hK₀, hhi⟩ := selfRepellingMeasure_effectiveRadius_gt_tendsto_zero_three hd
  refine ⟨ε₀, K₀, hε₀, hK₀, fun {β γ} hβ hγ ↦ ?_⟩
  have : ∀ N : ℕ, IsProbabilityMeasure (selfRepellingMeasure d d N β γ) := fun N ↦
    isProbabilityMeasure_selfRepellingMeasure β hγ.le
  exact tendsto_measureReal_Icc_one_of_tails
    (fun N ↦ selfRepellingMeasure d d N β γ)
    (fun N u ↦ effectiveRadius d d N u)
    (fun N ↦ measurable_effectiveRadius d d N)
    _ _ (hlo hβ hγ) (hhi hβ hγ)

/-- Unified statement of Theorem 1.1 covering both `d = 2` (`(i)`) and `d ≥ 3` (`(ii)`).
-/
theorem theorem_main {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε₀ K₀ : ℝ, 0 < ε₀ ∧ 0 < K₀ ∧
      ∀ {β γ : ℝ}, 0 < β → 0 < γ →
        (d = 2 →
          Tendsto
            (fun N : ℕ ↦
              (selfRepellingMeasure 2 2 N β γ).real
                {u : FieldSpace 2 2 N |
                  ε₀ * Real.sqrt (γ / (β + γ)) * (N : ℝ) *
                      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ effectiveRadius 2 2 N u ∧
                    effectiveRadius 2 2 N u ≤
                      K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) *
                        (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)})
            atTop (nhds 1)) ∧
        (3 ≤ d →
          Tendsto
            (fun N : ℕ ↦
              (selfRepellingMeasure d d N β γ).real
                {u : FieldSpace d d N |
                  ε₀ * (γ / (β + γ)) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ) ≤
                      effectiveRadius d d N u ∧
                    effectiveRadius d d N u ≤
                      K₀ * Real.sqrt ((β + γ) / β) * (N : ℝ) ^ ((d : ℝ) / 2)})
            atTop (nhds 1)) := by
  by_cases hd2 : d = 2
  · obtain ⟨ε₀, K₀, hε₀, hK₀, hmain2⟩ := theorem_main_two
    exact ⟨ε₀, K₀, hε₀, hK₀, fun hβ hγ ↦ ⟨fun _ ↦ hmain2 hβ hγ, fun hd3 ↦ by omega⟩⟩
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨ε₀, K₀, hε₀, hK₀, hmain3⟩ := theorem_main_three hd3
    exact ⟨ε₀, K₀, hε₀, hK₀, fun hβ hγ ↦ ⟨fun hd2' ↦ absurd hd2' hd2, fun _ ↦ hmain3 hβ hγ⟩⟩

end MainTheorem

end Papers.arxiv_2112_13007
