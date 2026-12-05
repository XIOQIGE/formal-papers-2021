module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.DuhamelKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Continuity, Initial Trace, Exterior Heat Equation, and Parabolic Comparison

This module establishes joint space-time continuity, the Dirac initial trace (`\label{mpeq}`),
the exterior classical free heat equation `∂ₜ p = (1/2) Δₓ p`, and the exterior parabolic minimum
principle (`\label{apos}`) for `dysonKernel v` from Koralov and Vainberg (`arXiv:2106.13307v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution Nat

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SpaceTime (d : ℕ) := ℝ × Space d × Space d

section ContinuityAndInitialTrace

variable {d : ℕ}

private theorem p0_le_rpow {t : ℝ} (ht : 0 < t) (x : Space d) :
    p0 t x ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  rw [p0_eq]; exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private theorem p0_le_rpow_of_le {t₁ t : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t) (x : Space d) :
    p0 t x ≤ (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2) := by
  have ht : 0 < t := ht₁.trans_le h
  refine (p0_le_rpow ht x).trans ?_
  rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))

private theorem p0_sub_le_heatKernel_of_mem {smin smax s : ℝ} (hsmin : 0 < smin)
    (hlb : smin ≤ s) (hub : s ≤ smax) {x x₀ : Space d} (hx : ‖x - x₀‖ ≤ 1) (z : Space d) :
    p0 s (x - z) ≤ (2 * (smax / smin)) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
      TauCeti.heatKernel smax (x₀ - z) := by
  have hs : 0 < s := hsmin.trans_le hlb; have hsmax : 0 < smax := hs.trans_le hub
  rw [p0_def]
  have hcomp := TauCeti.heatKernel_le_mul_heatKernel (half_pos hs)
    (div_le_div_of_nonneg_right hub zero_le_two) (x - z)
  have hratio : (smax / 2) / (s / 2) ≤ smax / smin := by
    rw [show (smax / 2) / (s / 2) = smax / s by field_simp]
    exact div_le_div_of_nonneg_left hsmax.le hsmin hlb
  have htr := TauCeti.heatKernel_add_le (half_pos hsmax) (x₀ - z) (x - x₀)
  rw [finrank_euclideanSpace_fin] at hcomp htr; rw [show 2 * (smax / 2) = smax by ring] at htr
  have hexp_le : Real.exp (‖x - x₀‖ ^ 2 / (4 * (smax / 2))) ≤ Real.exp (1 / (2 * smin)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : ‖x - x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - x₀)]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hrpow_le : ((smax / 2) / (s / 2)) ^ ((d : ℝ) / 2) ≤ (smax / smin) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hratio (by positivity)
  have h2rpow : (smax / smin) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) =
      (2 * (smax / smin)) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) zero_le_two, mul_comm]
  rw [show x - z = (x₀ - z) + (x - x₀) by abel] at hcomp ⊢
  calc TauCeti.heatKernel (s / 2) ((x₀ - z) + (x - x₀))
      ≤ (smax / smin) ^ ((d : ℝ) / 2) *
          TauCeti.heatKernel (smax / 2) ((x₀ - z) + (x - x₀)) :=
        hcomp.trans (mul_le_mul_of_nonneg_right hrpow_le
          (TauCeti.heatKernel_pos (by positivity) _).le)
    _ ≤ (smax / smin) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
          TauCeti.heatKernel smax (x₀ - z)) := by
        gcongr; exact htr.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (TauCeti.heatKernel_pos hsmax _).le)
    _ = (2 * (smax / smin)) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
          TauCeti.heatKernel smax (x₀ - z) := by rw [← mul_assoc, ← mul_assoc, h2rpow]

private theorem integral_p0_mul_p0_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : Space d) :
    (∫ z, p0 t (x - z) * p0 s (z - y)) = p0 (t + s) (x - y) := by
  rw [← congr_fun (p0_convolution_p0 (d := d) ht hs) (x - y), convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [show (fun z ↦ p0 t (x - z) * p0 s (z - y)) =
      fun z ↦ (fun u ↦ p0 t u * p0 s ((x - y) - u)) (x - z) by
    ext z; simp only [sub_sub_sub_cancel_left],
    integral_sub_left_eq_self (μ := volume) (fun u ↦ p0 t u * p0 s ((x - y) - u)) x]

private theorem integrable_p0_mul_p0_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : Space d) :
    Integrable fun z ↦ p0 t (x - z) * p0 s (z - y) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_p0_mul_p0_add ht hs]; exact (p0_pos (add_pos ht hs) (x - y)).ne'

private theorem continuousOn_p0_pair :
    ContinuousOn (fun q : ℝ × Space d ↦ p0 q.1 q.2) {q | 0 < q.1} := by
  rw [show (fun q : ℝ × Space d ↦ p0 q.1 q.2) =
      fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) by
    ext q; exact p0_eq q.1 q.2]
  intro q (hq0 : 0 < q.1)
  have h1 : ContinuousAt (fun q : ℝ × Space d ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2)) q :=
    ((continuous_const.mul continuous_fst).continuousAt (x := q)).rpow_const
      (Or.inl (mul_pos (by positivity) hq0).ne')
  have h2 : ContinuousAt (fun q : ℝ × Space d ↦ Real.exp (-‖q.2‖ ^ 2 / (2 * q.1))) q :=
    Real.continuous_exp.continuousAt.comp
      ((((continuous_norm.pow 2).comp continuous_snd).neg).continuousAt (x := q).div
        (continuous_const.mul continuous_fst).continuousAt (mul_pos zero_lt_two hq0).ne')
  exact (h1.mul h2).continuousWithinAt

/-- Joint continuity of each iterated Duhamel term `pₙ(t, x, y)` on `{t > 0} × ℝᵈ × ℝᵈ`. -/
theorem continuousOn_dysonTerm {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    ∀ n : ℕ, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dysonTerm v n q.1 q.2.1 q.2.2)
      {q | 0 < q.1}
  | 0 => continuousOn_p0_pair.comp
      (continuous_fst.prodMk (continuous_snd.fst.sub continuous_snd.snd)).continuousOn
      fun _ hq ↦ hq
  | n + 1 => by
      have ih := continuousOn_dysonTerm hv hM hvM n
      have hopen : IsOpen {q : SpaceTime d | 0 < q.1} := isOpen_lt continuous_const continuous_fst
      let G : SpaceTime d → ℝ → ℝ := fun q θ ↦
        q.1 * ∫ z, p0 (q.1 * (1 - θ)) (q.2.1 - z) * v z * dysonTerm v n (q.1 * θ) z q.2.2
      have hG_joint : ContinuousOn (fun p : SpaceTime d × ℝ ↦ G p.1 p.2)
          ({q | 0 < q.1} ×ˢ Ioo (0 : ℝ) 1) := by
        rw [(hopen.prod isOpen_Ioo).continuousOn_iff]; intro p₀ ⟨(ht₀ : 0 < p₀.1.1), hθ₀⟩
        set t₁ : ℝ := p₀.1.1 / 2; set t₂ : ℝ := 2 * p₀.1.1
        set a₁ : ℝ := p₀.2 / 2; set a₂ : ℝ := (1 + p₀.2) / 2; set x₀ : Space d := p₀.1.2.1
        have ht₁ : 0 < t₁ := half_pos ht₀; have ht₂ : 0 < t₂ := by positivity
        have ha₁ : 0 < a₁ := half_pos hθ₀.1
        have ha₂1 : 0 < 1 - a₂ := by dsimp [a₂]; linarith [hθ₀.2]
        let W : Set (SpaceTime d × ℝ) :=
          {p | t₁ < p.1.1 ∧ p.1.1 < t₂ ∧ ‖p.1.2.1 - x₀‖ < 1 ∧ a₁ < p.2 ∧ p.2 < a₂}
        have hW_open : IsOpen W :=
          (isOpen_lt continuous_const continuous_fst.fst).inter
            ((isOpen_lt continuous_fst.fst continuous_const).inter
              ((isOpen_lt (continuous_fst.snd.fst.sub continuous_const).norm continuous_const).inter
                ((isOpen_lt continuous_const continuous_snd).inter
                  (isOpen_lt continuous_snd continuous_const))))
        have hp₀W : p₀ ∈ W := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith, by simp [x₀],
          by dsimp [a₁]; linarith [hθ₀.1], by dsimp [a₂]; linarith [hθ₀.2]⟩
        let smin : ℝ := t₁ * (1 - a₂); let smax : ℝ := t₂ * (1 - a₁)
        have hsmin : 0 < smin := mul_pos ht₁ ha₂1
        have hsmax : 0 < smax := mul_pos ht₂ (by dsimp [a₁]; linarith [hθ₀.2])
        let C₁ : ℝ := (2 * (smax / smin)) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
          (M * ((M * t₂) ^ n / (n ! : ℝ)) * (2 * Real.pi * (t₁ * a₁)) ^ (-(d : ℝ) / 2))
        refine continuous_fst.fst.continuousAt.mul
          (continuousAt_of_dominated (bound := fun z ↦ C₁ * TauCeti.heatKernel smax (x₀ - z))
            ?_ ?_ (((TauCeti.integrable_heatKernel hsmax).comp_sub_left x₀).const_mul C₁) ?_)
        · filter_upwards [hW_open.mem_nhds hp₀W] with p hp
          have hpt : 0 < p.1.1 := ht₁.trans hp.1
          have hc1 : Continuous fun z : Space d ↦ p0 (p.1.1 * (1 - p.2)) (p.1.2.1 - z) :=
            continuousOn_p0_pair.comp_continuous
              (continuous_const.prodMk (continuous_const.sub continuous_id))
              fun _ ↦ mul_pos hpt (lt_trans ha₂1 (sub_lt_sub_left hp.2.2.2.2 1))
          have hc2 : Continuous fun z : Space d ↦ dysonTerm v n (p.1.1 * p.2) z p.1.2.2 :=
            ih.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
              fun _ ↦ mul_pos hpt (ha₁.trans hp.2.2.2.1)
          exact ((hc1.measurable.mul hv).mul hc2.measurable).aestronglyMeasurable
        · filter_upwards [hW_open.mem_nhds hp₀W] with p ⟨hp1, hp2, hpx, hpa1, hpa2⟩
          refine ae_of_all _ fun z ↦ ?_
          have hp1θ : 1 - a₂ < 1 - p.2 := sub_lt_sub_left hpa2 1
          have hs1_lb : smin < p.1.1 * (1 - p.2) := mul_lt_mul'' hp1 hp1θ ht₁.le ha₂1.le
          have hs1_ub : p.1.1 * (1 - p.2) ≤ smax :=
            mul_le_mul hp2.le (sub_le_sub_left hpa1.le 1) (ha₂1.trans hp1θ).le ht₂.le
          have hs1 : 0 < p.1.1 * (1 - p.2) := hsmin.trans hs1_lb
          have hs2_lb : t₁ * a₁ < p.1.1 * p.2 := mul_lt_mul'' hp1 hpa1 ht₁.le ha₁.le
          have hs2 : 0 < p.1.1 * p.2 := (mul_pos ht₁ ha₁).trans hs2_lb
          have hp2_le1 : p.2 ≤ 1 := hpa2.le.trans (by dsimp [a₂]; linarith [hθ₀.2])
          have hmt : (M * (p.1.1 * p.2)) ^ n ≤ (M * t₂) ^ n :=
            pow_le_pow_left₀ (mul_nonneg hM hs2.le)
              (mul_le_mul_of_nonneg_left (by nlinarith [ht₁]) hM) n
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hs1 (p.1.2.1 - z))]
          have hb1 := p0_sub_le_heatKernel_of_mem hsmin hs1_lb.le hs1_ub hpx.le z
          have hb1_nn : 0 ≤ (2 * (smax / smin)) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
              TauCeti.heatKernel smax (x₀ - z) :=
            mul_nonneg (by positivity) (TauCeti.heatKernel_pos hsmax _).le
          have hb2 := (abs_dysonTerm_le hv hM hvM hs2 n z p.1.2.2).trans
            (mul_le_mul (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
              (p0_le_rpow_of_le (mul_pos ht₁ ha₁) hs2_lb.le _) (p0_pos hs2 _).le
              (div_nonneg (pow_nonneg (mul_nonneg hM ht₂.le) n) (Nat.cast_nonneg _)))
          have h12 := mul_le_mul (mul_le_mul hb1 (hvM z) (abs_nonneg _) hb1_nn) hb2
            (abs_nonneg _) (mul_nonneg hb1_nn hM)
          dsimp only [C₁]; linarith [show (2 * (smax / smin)) ^ ((d : ℝ) / 2) *
            Real.exp (1 / (2 * smin)) * TauCeti.heatKernel smax (x₀ - z) * M *
            ((M * t₂) ^ n / (n ! : ℝ) * (2 * Real.pi * (t₁ * a₁)) ^ (-(d : ℝ) / 2)) =
            (2 * (smax / smin)) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * smin)) *
            (M * ((M * t₂) ^ n / (n ! : ℝ)) * (2 * Real.pi * (t₁ * a₁)) ^ (-(d : ℝ) / 2)) *
            TauCeti.heatKernel smax (x₀ - z) by ring]
        · refine ae_of_all _ fun z ↦ ?_
          have hc1 : ContinuousAt (fun p : SpaceTime d × ℝ ↦
              p0 (p.1.1 * (1 - p.2)) (p.1.2.1 - z)) p₀ :=
            (continuousOn_p0_pair.continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
              (show 0 < p₀.1.1 * (1 - p₀.2) from mul_pos ht₀ (sub_pos.mpr hθ₀.2)))).comp
              ((continuous_fst.fst.mul (continuous_const.sub continuous_snd)).prodMk
                (continuous_fst.snd.fst.sub continuous_const)).continuousAt
          have hc2 : ContinuousAt (fun p : SpaceTime d × ℝ ↦
              dysonTerm v n (p.1.1 * p.2) z p.1.2.2) p₀ :=
            (ih.continuousAt (hopen.mem_nhds (show 0 < p₀.1.1 * p₀.2 from mul_pos ht₀ hθ₀.1))).comp
              ((continuous_fst.fst.mul continuous_snd).prodMk
                (continuous_const.prodMk continuous_fst.snd.snd)).continuousAt
          exact (hc1.mul continuousAt_const).mul hc2
      rw [hopen.continuousOn_iff]; intro q₀ (ht₀ : 0 < q₀.1)
      set t₁ : ℝ := q₀.1 / 2; set t₂ : ℝ := 2 * q₀.1
      have ht₁ : 0 < t₁ := half_pos ht₀; have ht₂ : 0 < t₂ := by positivity
      let U : Set (SpaceTime d) := {q | t₁ < q.1 ∧ q.1 < t₂}
      have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)
      have hq₀U : q₀ ∈ U := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
      have hrep : ∀ q ∈ U, dysonTerm v (n + 1) q.1 q.2.1 q.2.2 = ∫ θ in Ioo (0 : ℝ) 1, G q θ := by
        intro q hq; have hqt : 0 < q.1 := ht₁.trans hq.1
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun s ↦ ∫ z, p0 (q.1 - s) (q.2.1 - z) * v z * dysonTerm v n s z q.2.2) hqt.ne'
          (a := (0 : ℝ)) (b := 1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        rw [dysonTerm_succ, show (∫ s in (0 : ℝ)..q.1, ∫ z, p0 (q.1 - s) (q.2.1 - z) * v z *
            dysonTerm v n s z q.2.2) = q.1 * ∫ θ in (0 : ℝ)..1, ∫ z,
            p0 (q.1 - q.1 * θ) (q.2.1 - z) * v z * dysonTerm v n (q.1 * θ) z q.2.2 by
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hqt.ne', one_mul],
          intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        dsimp only [G]; rw [show q.1 - q.1 * θ = q.1 * (1 - θ) by ring]
      let Bθ : ℝ := t₂ * M * ((M * t₂) ^ n / (n ! : ℝ)) * (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2)
      have hInt_cont : ContinuousAt (fun q ↦ ∫ θ in Ioo (0 : ℝ) 1, G q θ) q₀ := by
        refine continuousAt_of_dominated (bound := fun _ ↦ Bθ) ?_ ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        · filter_upwards [hU_open.mem_nhds hq₀U] with q hq
          exact (hG_joint.comp (continuous_const.prodMk continuous_id).continuousOn
            fun θ hθ ↦ ⟨ht₁.trans hq.1, hθ⟩).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [hU_open.mem_nhds hq₀U] with q hq
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_
          have hqt : 0 < q.1 := ht₁.trans hq.1
          have hs1 : 0 < q.1 * (1 - θ) := mul_pos hqt (sub_pos.mpr hθ.2)
          have hs2 : 0 < q.1 * θ := mul_pos hqt hθ.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hqt]
          have hI : |∫ z, p0 (q.1 * (1 - θ)) (q.2.1 - z) * v z *
              dysonTerm v n (q.1 * θ) z q.2.2| ≤
              (M * ((M * (q.1 * θ)) ^ n / (n ! : ℝ))) * p0 q.1 (q.2.1 - q.2.2) := by
            calc |∫ z, p0 (q.1 * (1 - θ)) (q.2.1 - z) * v z * dysonTerm v n (q.1 * θ) z q.2.2|
                ≤ ∫ z, (M * ((M * (q.1 * θ)) ^ n / (n ! : ℝ))) *
                    (p0 (q.1 * (1 - θ)) (q.2.1 - z) * p0 (q.1 * θ) (z - q.2.2)) := by
                  rw [← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le
                    ((integrable_p0_mul_p0_add hs1 hs2 q.2.1 q.2.2).const_mul _)
                    (ae_of_all _ fun z ↦ ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hs1 (q.2.1 - z))]
                  have h12 := mul_le_mul
                    (mul_le_mul_of_nonneg_left (hvM z) (p0_pos hs1 (q.2.1 - z)).le)
                    (abs_dysonTerm_le hv hM hvM hs2 n z q.2.2) (abs_nonneg _)
                    (mul_nonneg (p0_pos hs1 (q.2.1 - z)).le hM)
                  linarith [show p0 (q.1 * (1 - θ)) (q.2.1 - z) * M *
                      ((M * (q.1 * θ)) ^ n / (n ! : ℝ) * p0 (q.1 * θ) (z - q.2.2)) =
                    (M * ((M * (q.1 * θ)) ^ n / (n ! : ℝ))) *
                      (p0 (q.1 * (1 - θ)) (q.2.1 - z) * p0 (q.1 * θ) (z - q.2.2)) by ring]
              _ = (M * ((M * (q.1 * θ)) ^ n / (n ! : ℝ))) * p0 q.1 (q.2.1 - q.2.2) := by
                  rw [integral_const_mul, integral_p0_mul_p0_add hs1 hs2,
                    show q.1 * (1 - θ) + q.1 * θ = q.1 by ring]
          have hmt : (M * (q.1 * θ)) ^ n ≤ (M * t₂) ^ n :=
            pow_le_pow_left₀ (mul_nonneg hM hs2.le)
              (mul_le_mul_of_nonneg_left (by nlinarith [hq.2, hθ.2]) hM) n
          have hcoef : q.1 * ((M * ((M * (q.1 * θ)) ^ n / (n ! : ℝ))) * p0 q.1 (q.2.1 - q.2.2)) ≤
              t₂ * (M * ((M * t₂) ^ n / (n ! : ℝ)) * (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2)) :=
            mul_le_mul hq.2.le
              (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmt
                (Nat.cast_nonneg _)) hM) (p0_le_rpow_of_le ht₁ hq.1.le _) (p0_pos hqt _).le
                (by positivity))
              (mul_nonneg (by positivity) (p0_pos hqt _).le) ht₂.le
          dsimp only [Bθ]; linarith [mul_le_mul_of_nonneg_left hI hqt.le]
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦
            (hG_joint.continuousAt ((hopen.prod isOpen_Ioo).mem_nhds ⟨ht₀, hθ⟩)).comp
              (continuous_id.prodMk continuous_const).continuousAt
      exact hInt_cont.congr_of_eventuallyEq
        (by filter_upwards [hU_open.mem_nhds hq₀U] with q hq using hrep q hq)

/-- Joint continuity of the Dyson–Volterra fundamental solution `p(t, x, y)` on
`{t > 0} × ℝᵈ × ℝᵈ` when `v` is measurable and bounded. -/
theorem continuousOn_dysonKernel {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dysonKernel v q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  rw [(isOpen_lt continuous_const continuous_fst).continuousOn_iff]; intro q₀ (ht₀ : 0 < q₀.1)
  set t₁ : ℝ := q₀.1 / 2; set t₂ : ℝ := 2 * q₀.1
  have ht₁ : 0 < t₁ := half_pos ht₀; have ht₂ : 0 < t₂ := by positivity
  let U : Set (SpaceTime d) := {q | t₁ < q.1 ∧ q.1 < t₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  refine ContinuousOn.continuousAt ?_ (hU_open.mem_nhds ⟨by dsimp [t₁]; linarith,
    by dsimp [t₂]; linarith⟩)
  simp_rw [dysonKernel_def]
  refine continuousOn_tsum
    (u := fun n : ℕ ↦ (M * t₂) ^ n / (n ! : ℝ) * (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2))
    (fun n ↦ (continuousOn_dysonTerm hv hM hvM n).mono fun q hq ↦ ht₁.trans hq.1)
    ((Real.summable_pow_div_factorial (M * t₂)).mul_right _) fun n q hq ↦ ?_
  have hqt : 0 < q.1 := ht₁.trans hq.1; rw [Real.norm_eq_abs]
  have hmt : (M * q.1) ^ n ≤ (M * t₂) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hM hqt.le) (mul_le_mul_of_nonneg_left hq.2.le hM) n
  exact (abs_dysonTerm_le hv hM hvM hqt n q.2.1 q.2.2).trans
    (mul_le_mul (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
      (p0_le_rpow_of_le ht₁ hq.1.le _) (p0_pos hqt _).le (by positivity))

/-- Initial-datum approximate-identity limit (`\label{mpeq}`, `p(0, x, y) = δ_y(x)`): for bounded
continuous `f : ℝᵈ → ℝ`, `∫ y, p(t, x, y) f(y) dy → f(x)` as `t → 0⁺`. -/
theorem tendsto_integral_dysonKernel_mul {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M B : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfB : ∀ y, |f y| ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ ∫ y, dysonKernel v t x y * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hB0 : 0 ≤ B := (abs_nonneg (f x)).trans (hfB x)
  have hp0_tend : Tendsto (fun t : ℝ ↦ ∫ y, p0 t (x - y) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
    have hhalf : Tendsto (fun t : ℝ ↦ (t / 2, x)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 x) :=
      (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.div_const 2).continuousWithinAt.tendsto).mono_right (by norm_num),
          eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ half_pos ht⟩).prodMk
        tendsto_const_nhds
    refine ((TauCeti.tendsto_heatKernel_convolution hf.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hfB y)
      hf.continuousAt).comp hhalf).congr'
      (eventually_nhdsWithin_of_forall fun t (_ : 0 < t) ↦ ?_)
    dsimp only [Function.comp_apply]; rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← p0_def]
    rw [show (fun y ↦ p0 t (x - y) * f y) = fun y ↦ (fun z ↦ p0 t z * f (x - z)) (x - y) by
      ext y; simp only [sub_sub_cancel],
      integral_sub_left_eq_self (μ := volume) (fun z ↦ p0 t z * f (x - z)) x]
  have hdiff_tend : Tendsto
      (fun t : ℝ ↦ (∫ y, dysonKernel v t x y * f y) - ∫ y, p0 t (x - y) * f y)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp M * M * B * t) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hint_p0 : Integrable fun y ↦ p0 t (x - y) :=
        (TauCeti.integrable_heatKernel (half_pos ht.1)).comp_sub_left x
      have hint1 : Integrable fun y ↦ dysonKernel v t x y * f y := by
        have hc : Continuous fun y ↦ dysonKernel v t x y * f y :=
          ((continuousOn_dysonKernel hv hM hvM).comp_continuous
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ ht.1).mul hf
        refine (hint_p0.const_mul (Real.exp (M * t) * B)).mono' hc.aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |dysonKernel v t x y| * |f y|
            ≤ (Real.exp (M * t) * p0 t (x - y)) * B :=
              mul_le_mul (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht.1 x y) (hfB y)
                (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) (p0_pos ht.1 (x - y)).le)
          _ = Real.exp (M * t) * B * p0 t (x - y) := by ring
      have hint2 : Integrable fun y ↦ p0 t (x - y) * f y := by
        have hc : Continuous fun y ↦ p0 t (x - y) * f y :=
          (continuousOn_p0_pair.comp_continuous
            (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ht.1).mul hf
        refine (hint_p0.const_mul B).mono' hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos ht.1 (x - y)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hfB y) (p0_pos ht.1 (x - y)).le
      rw [← integral_sub hint1 hint2]
      calc ‖∫ y, (dysonKernel v t x y * f y - p0 t (x - y) * f y)‖
          ≤ ∫ y, (Real.exp M * M * B * t) * p0 t (x - y) := by
            refine norm_integral_le_of_norm_le (hint_p0.const_mul _) (ae_of_all _ fun y ↦ ?_)
            rw [show dysonKernel v t x y * f y - p0 t (x - y) * f y =
              (dysonKernel v t x y - p0 t (x - y)) * f y by ring, Real.norm_eq_abs, abs_mul]
            calc |dysonKernel v t x y - p0 t (x - y)| * |f y|
                ≤ (Real.exp M * M * t * p0 t (x - y)) * B :=
                  mul_le_mul (abs_dysonKernel_sub_p0_le_shortTime hv hM hvM ht.1 ht.2.le x y)
                    (hfB y) (abs_nonneg _)
                    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hM) ht.1.le)
                      (p0_pos ht.1 (x - y)).le)
              _ = (Real.exp M * M * B * t) * p0 t (x - y) := by ring
        _ = Real.exp M * M * B * t := by
            rw [integral_const_mul, integral_sub_left_eq_self (μ := volume) (p0 t) x,
              integral_p0 ht.1, mul_one]
    · have hc : Continuous fun t : ℝ ↦ Real.exp M * M * B * t := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hp0_tend.add hdiff_tend

end ContinuityAndInitialTrace

section ExteriorHeatEquationAndComparison

variable {d : ℕ}

private def rpowExpGlue (c u : ℝ) : ℝ := if u ≤ 0 then 0 else u ^ c * Real.exp (-u⁻¹)

private theorem tendsto_rpowExpGlue_zero (c : ℝ) : Tendsto (rpowExpGlue c) (𝓝 0) (𝓝 0) := by
  unfold rpowExpGlue; refine tendsto_const_nhds.if ?_
  have hlim : Tendsto (fun u : ℝ ↦ (u⁻¹) ^ (-c) * Real.exp (-1 * u⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-c) 1 one_pos).comp tendsto_inv_nhdsGT_zero
  have hset : {u : ℝ | ¬u ≤ 0} = Ioi 0 := by ext u; exact (not_le : ¬u ≤ 0 ↔ 0 < u)
  rw [hset]; refine hlim.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv, neg_one_mul]

private theorem hasDerivAt_rpowExpGlue (c u : ℝ) :
    HasDerivAt (rpowExpGlue c) (c * rpowExpGlue (c - 1) u + rpowExpGlue (c - 2) u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [rpowExpGlue, hu.le, ↓reduceIte, mul_zero, add_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hu] with x hx using ite_eq_left hx.le)
  · rw [show c * rpowExpGlue (c - 1) 0 + rpowExpGlue (c - 2) 0 = 0 by simp [rpowExpGlue],
      hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_rpowExpGlue_zero (c - 1)).mono_left inf_le_left).congr fun x ↦ ?_
    rw [slope_def_field, show rpowExpGlue c 0 = 0 by simp [rpowExpGlue], sub_zero, sub_zero]
    by_cases hx : x ≤ 0
    · simp [rpowExpGlue, hx]
    · push Not at hx; simp only [rpowExpGlue, not_le.mpr hx, ↓reduceIte, div_eq_mul_inv]
      have hpow : x ^ c * x⁻¹ = x ^ (c - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, sub_eq_add_neg]
      rw [← hpow]; ring
  · have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ c) (c * u ^ (c - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹)) (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
      simpa using (((hasDerivAt_inv hu.ne').neg).exp)
    refine ((hd1.mul hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hu] with x hx using ite_eq_right (not_le.mpr hx)
    · simp only [rpowExpGlue, not_le.mpr hu, ↓reduceIte]
      have hpow2 : u ^ c * (u ^ 2)⁻¹ = u ^ (c - 2) := by
        rw [← div_eq_mul_inv, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu]; norm_num
      rw [show c * u ^ (c - 1) * Real.exp (-u⁻¹) + u ^ c * (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) =
        c * (u ^ (c - 1) * Real.exp (-u⁻¹)) + (u ^ c * (u ^ 2)⁻¹) * Real.exp (-u⁻¹) by ring, hpow2]

private theorem contDiff_rpowExpGlue (n : ℕ∞) (c : ℝ) : ContDiff ℝ n (rpowExpGlue c) := by
  refine contDiff_all_iff_nat.mpr (fun m ↦ ?_) n
  induction m generalizing c with
  | zero =>
      exact contDiff_zero.mpr
        (Differentiable.continuous fun u ↦ (hasDerivAt_rpowExpGlue c u).differentiableAt)
  | succ m ihm =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
      refine contDiff_succ_iff_deriv.mpr
        ⟨fun u ↦ (hasDerivAt_rpowExpGlue c u).differentiableAt, by simp, ?_⟩
      rw [show deriv (rpowExpGlue c) = fun u ↦ c * rpowExpGlue (c - 1) u + rpowExpGlue (c - 2) u
        from funext fun u ↦ (hasDerivAt_rpowExpGlue c u).deriv]
      exact (contDiff_const.mul (ihm (c - 1))).add (ihm (c - 2))

private def p0Ext (q : ℝ × Space d) : ℝ := if 0 < q.1 then p0 q.1 q.2 else 0

private theorem contDiffOn_p0Ext : ContDiffOn ℝ (⊤ : ℕ∞) p0Ext {q : ℝ × Space d | q.2 ≠ 0} := by
  let W : Set (ℝ × Space d) := {q | q.2 ≠ 0}
  refine ContDiffOn.congr (f := fun q : ℝ × Space d ↦
      (Real.pi * ‖q.2‖ ^ 2) ^ (-(d : ℝ) / 2) *
        rpowExpGlue (-(d : ℝ) / 2) (2 * q.1 / ‖q.2‖ ^ 2)) ?_ fun q hq ↦ ?_
  · have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Space d ↦ ‖q.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Space d ↦
        (Real.pi * ‖q.2‖ ^ 2) ^ (-(d : ℝ) / 2)) W :=
      (contDiff_const.mul hnsq).contDiffOn.rpow_const_of_ne fun q hq ↦
        (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hq))).ne'
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Space d ↦ 2 * q.1 / ‖q.2‖ ^ 2) W :=
      (contDiff_const.mul contDiff_fst).contDiffOn.div hnsq.contDiffOn fun q hq ↦
        (sq_pos_of_pos (norm_pos_iff.mpr hq)).ne'
    exact hc1.mul ((contDiff_rpowExpGlue ⊤ _).comp_contDiffOn hc2)
  · have hne : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hnorm_pos : 0 < ‖q.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
    by_cases hq1 : 0 < q.1
    · have hu_pos : 0 < 2 * q.1 / ‖q.2‖ ^ 2 := div_pos (by positivity) hnorm_pos
      simp only [p0Ext, hq1, ↓reduceIte, rpowExpGlue, not_le.mpr hu_pos, p0_eq]
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) hu_pos.le,
        show Real.pi * ‖q.2‖ ^ 2 * (2 * q.1 / ‖q.2‖ ^ 2) = 2 * Real.pi * q.1 by field_simp [hne],
        show -(2 * q.1 / ‖q.2‖ ^ 2)⁻¹ = -‖q.2‖ ^ 2 / (2 * q.1) by field_simp [hne]]
    · have hle : 2 * q.1 / ‖q.2‖ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hnorm_pos.le
      simp [p0Ext, hq1, rpowExpGlue, hle]

private def dysonWeight (v : Space d → ℝ) (y : Space d) (sz : ℝ × Space d) : ℝ :=
  if 0 < sz.1 then v sz.2 * dysonKernel v sz.1 sz.2 y else 0

private def duhamelBox (d : ℕ) (T R₀ : ℝ) : Set (ℝ × Space d) := Icc 0 T ×ˢ closedBall 0 R₀

private theorem integrable_dysonWeight_subtype {v : Space d → ℝ}
    (hv : Measurable v) {M T R₀ : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (_hT : 0 < T)
    (y : Space d) :
    Integrable (fun p : ↥(duhamelBox d T R₀) ↦ dysonWeight v y p.val)
      (Measure.comap Subtype.val volume) := by
  have hK_meas : MeasurableSet (duhamelBox d T R₀) :=
    measurableSet_Icc.prod measurableSet_closedBall
  change Integrable (dysonWeight v y ∘ Subtype.val) (Measure.comap Subtype.val volume)
  rw [← integrableOn_iff_comap_subtypeVal hK_meas]
  let S₀ : Set (ℝ × Space d) := Ioo 0 T ×ˢ closedBall 0 R₀
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo.prod measurableSet_closedBall
  have hbox_eq : (volume : Measure (ℝ × Space d)).restrict (duhamelBox d T R₀) =
      (volume : Measure (ℝ × Space d)).restrict S₀ := by
    rw [Measure.volume_eq_prod, duhamelBox, show S₀ = Ioo 0 T ×ˢ closedBall 0 R₀ from rfl,
      ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  change Integrable (dysonWeight v y)
    ((volume : Measure (ℝ × Space d)).restrict (duhamelBox d T R₀))
  rw [hbox_eq]; change IntegrableOn (dysonWeight v y) S₀ volume
  rw [integrableOn_congr_fun (f := dysonWeight v y)
    (g := fun sz : ℝ × Space d ↦ v sz.2 * dysonKernel v sz.1 sz.2 y)
    (fun (sz : ℝ × Space d) (hsz : sz ∈ S₀) ↦ ite_eq_left hsz.1.1) hS₀_meas]
  unfold IntegrableOn
  have hmeas_eq : (volume : Measure (ℝ × Space d)).restrict S₀ =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict (closedBall 0 R₀)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have haesm : AEStronglyMeasurable (fun sz : ℝ × Space d ↦ v sz.2 * dysonKernel v sz.1 sz.2 y)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (closedBall 0 R₀))) := by
    rw [← hmeas_eq]; exact (hv.comp continuous_snd.measurable).aestronglyMeasurable.mul
      (((continuousOn_dysonKernel hv hM hvM).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun (sz : ℝ × Space d) (hsz : sz ∈ S₀) ↦ hsz.1.1).aestronglyMeasurable hS₀_meas)
  rw [hmeas_eq, integrable_prod_iff haesm]
  have hbd : ∀ s ∈ Ioo (0 : ℝ) T, ∀ z,
      ‖v z * dysonKernel v s z y‖ ≤ (M * Real.exp (M * T)) * p0 s (z - y) := fun s hs z ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hM)
    calc |v z| * |dysonKernel v s z y|
        ≤ M * (Real.exp (M * s) * p0 s (z - y)) :=
          mul_le_mul (hvM z) (abs_dysonKernel_le_exp_mul_p0 hv hM hvM hs.1 z y) (abs_nonneg _) hM
      _ ≤ (M * Real.exp (M * T)) * p0 s (z - y) := by
          linarith [mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp (p0_pos hs.1 (z - y)).le) hM]
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_, ?_⟩
  · have hc : Continuous fun z ↦ dysonKernel v s z y :=
      (continuousOn_dysonKernel hv hM hvM).comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)) fun _ ↦ hs.1
    exact (((TauCeti.integrable_heatKernel (half_pos hs.1)).comp_sub_right y).restrict.const_mul
      (M * Real.exp (M * T))).mono' (hv.mul hc.measurable).aestronglyMeasurable
      (ae_of_all _ (hbd s hs))
  · have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    refine (integrable_const (M * Real.exp (M * T))).mono' haesm.norm.integral_prod_right'
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hp0 := (TauCeti.integrable_heatKernel (half_pos hs.1)).comp_sub_right y
    calc (∫ z in closedBall 0 R₀, ‖v z * dysonKernel v s z y‖)
        ≤ ∫ z in closedBall 0 R₀, (M * Real.exp (M * T)) * p0 s (z - y) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hp0.restrict.const_mul _) (ae_of_all _ (hbd s hs))
      _ ≤ ∫ z, (M * Real.exp (M * T)) * p0 s (z - y) :=
          setIntegral_le_integral (hp0.const_mul _)
            (ae_of_all _ fun z ↦ mul_nonneg (by positivity) (p0_pos hs.1 (z - y)).le)
      _ = M * Real.exp (M * T) := by
          rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (p0 s) y,
            integral_p0 hs.1, mul_one]

private theorem norm_sub_ne_zero_of_lt {R₀ : ℝ} {x z : Space d}
    (hx : R₀ < ‖x‖) (hz : z ∈ closedBall (0 : Space d) R₀) : x - z ≠ 0 := by
  rw [mem_closedBall_zero_iff] at hz; intro h0; rw [sub_eq_zero.mp h0] at hx; linarith

private instance instCompactDuhamelBox (d : ℕ) (T R₀ : ℝ) : CompactSpace ↥(duhamelBox d T R₀) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod (isCompact_closedBall 0 R₀))

private theorem duhamel_eq_subtype_integral {v : Space d → ℝ} (hv : Measurable v)
    {M T R₀ t' : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R₀ < ‖z‖ → v z = 0) (ht'0 : 0 < t') (ht'T : t' < T)
    {x' : Space d} (hx' : R₀ < ‖x'‖) (y : Space d) :
    (∫ s in (0 : ℝ)..t', ∫ z, p0 (t' - s) (x' - z) * v z * dysonKernel v s z y) =
      ∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val • p0Ext (t' - p.val.1, x' - p.val.2)
        ∂Measure.comap Subtype.val volume := by
  have hT : 0 < T := ht'0.trans ht'T
  have hK_meas : MeasurableSet (duhamelBox d T R₀) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hF_sub : Integrable (fun p : ↥(duhamelBox d T R₀) ↦
      dysonWeight v y p.val • p0Ext (t' - p.val.1, x' - p.val.2))
      (Measure.comap Subtype.val volume) :=
    TauCeti.integrable_smul_of_continuousOn
      (W := {xq : Space d × (ℝ × Space d) | xq.1 - xq.2.2 ≠ 0})
      (F := fun xq ↦ p0Ext (t' - xq.2.1, xq.1 - xq.2.2))
      (integrable_dysonWeight_subtype hv hM hvM (R₀ := R₀) hT y) continuous_subtype_val
      (contDiffOn_p0Ext.continuousOn.comp ((continuous_const.sub continuous_snd.fst).prodMk
        (continuous_fst.sub continuous_snd.snd)).continuousOn fun _ h ↦ h)
      fun p ↦ norm_sub_ne_zero_of_lt hx' p.property.2
  have hprod_int : Integrable (fun sz : ℝ × Space d ↦
      dysonWeight v y sz • p0Ext (t' - sz.1, x' - sz.2))
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (closedBall 0 R₀))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_iff_comap_subtypeVal hK_meas).mpr hF_sub
  rw [integral_subtype_comap hK_meas (fun sz ↦ dysonWeight v y sz • p0Ext (t' - sz.1, x' - sz.2)),
    show (∫ sz in duhamelBox d T R₀, dysonWeight v y sz • p0Ext (t' - sz.1, x' - sz.2)) =
      ∫ s in Icc 0 T, ∫ z in closedBall 0 R₀, dysonWeight v y (s, z) • p0Ext (t' - s, x' - z) by
      rw [duhamelBox, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod_int],
    ← setIntegral_congr_set Ioc_ae_eq_Icc]
  have hsl_int : IntegrableOn (fun s : ℝ ↦
      ∫ z in closedBall 0 R₀, dysonWeight v y (s, z) • p0Ext (t' - s, x' - z)) (Ioc 0 T) := by
    rw [integrableOn_congr_set_ae Ioc_ae_eq_Icc]; exact hprod_int.integral_prod_left
  have hzero_tail : (∫ s in Ioc t' T,
      ∫ z in closedBall 0 R₀, dysonWeight v y (s, z) • p0Ext (t' - s, x' - z)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [p0Ext, not_lt.mpr (sub_nonpos.mpr hs.1.le)]
  rw [← Ioc_union_Ioc_eq_Ioc ht'0.le ht'T.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hsl_int.mono_set (Ioc_subset_Ioc_right ht'T.le))
      (hsl_int.mono_set (Ioc_subset_Ioc_left ht'0.le)),
    hzero_tail, add_zero, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le ht'0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : Space d) R₀
  · simp only [indicator_of_mem hz, dysonWeight, hs.1, ↓reduceIte, p0Ext, sub_pos.mpr hs.2,
      smul_eq_mul]; ring
  · simp [indicator_of_notMem hz, hv_supp z (not_le.mp (mt mem_closedBall_zero_iff.mpr hz))]

/-- Smooth spatial regularity of `x ↦ p(t, x, y)` on the exterior domain `{x | R₀ < ‖x‖}` when `v`
is measurable, bounded, and supported in `closedBall 0 R₀`. -/
theorem contDiffOn_dysonKernel_exterior {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M R₀ t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R₀ < ‖z‖ → v z = 0) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x' ↦ dysonKernel v t x' y)
      {x' : EuclideanSpace ℝ (Fin d) | R₀ < ‖x'‖} := by
  set T : ℝ := 2 * t; have hT : 0 < T := by positivity
  have htT : t < T := by dsimp [T]; linarith
  have hFx : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun xq : Space d × (ℝ × Space d) ↦ p0Ext (t - xq.2.1, xq.1 - xq.2.2))
      {xq | xq.1 - xq.2.2 ≠ 0} :=
    contDiffOn_p0Ext.comp ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_fst.sub (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ h ↦ h
  have hD_smooth := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (integrable_dysonWeight_subtype hv hM hvM (R₀ := R₀) hT y) continuous_subtype_val
    (isOpen_ne.preimage (continuous_fst.sub continuous_snd.snd)) hFx
    (U := {x' : Space d | R₀ < ‖x'‖}) fun _ hx' p ↦ norm_sub_ne_zero_of_lt hx' p.property.2
  have hp0_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Space d ↦ p0 t (x' - y)) :=
    ((TauCeti.contDiff_heatKernel (t / 2)).comp (contDiff_id.sub contDiff_const)).of_le le_top
  refine (hp0_smooth.contDiffOn.add hD_smooth).congr fun x' hx' ↦ ?_
  rw [dysonKernel_eq_p0_add_duhamel hv hM hvM ht x' y,
    duhamel_eq_subtype_integral hv hM hvM hv_supp ht htT hx' y]

/-- `C²` spatial regularity of `x' ↦ p(t, x', y)` at any exterior point `R₀ < ‖x‖`. -/
theorem contDiffAt_dysonKernel_exterior {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M R₀ t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R₀ < ‖z‖ → v z = 0) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : R₀ < ‖x‖) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 2 (fun x' ↦ dysonKernel v t x' y) x :=
  ((contDiffOn_dysonKernel_exterior hv hM hvM hv_supp ht y).contDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).of_le (by simp)

private theorem duhamel_deriv_eq_half_laplacian {v : Space d → ℝ} (_hv : Measurable v)
    {M T R₀ t : ℝ} (_hM : 0 ≤ M) (_hvM : ∀ z, |v z| ≤ M) (_hT : 0 < T)
    (x y : Space d) :
    (∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val •
        deriv (fun t' ↦ p0Ext (t' - p.val.1, x - p.val.2)) t
        ∂Measure.comap Subtype.val volume) = (1 / 2) *
      ∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val •
        laplacian (fun x' : Space d ↦ p0Ext (t - p.val.1, x' - p.val.2)) x
        ∂Measure.comap Subtype.val volume := by
  have hK_meas : MeasurableSet (duhamelBox d T R₀) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hnull_t : (volume : Measure (ℝ × Space d)) ({sz | sz.1 = t}) = 0 := by
    rw [show ({sz : ℝ × Space d | sz.1 = t}) = {t} ×ˢ univ by ext sz; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [integral_subtype_comap hK_meas
      (fun sz ↦ dysonWeight v y sz • deriv (fun t' ↦ p0Ext (t' - sz.1, x - sz.2)) t),
    integral_subtype_comap hK_meas (fun sz ↦ dysonWeight v y sz •
      laplacian (fun x' : Space d ↦ p0Ext (t - sz.1, x' - sz.2)) x), ← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr hnull_t] with sz (hne : sz.1 ≠ t)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hts : 0 < t - sz.1 := sub_pos.mpr hlt
    have hdt : deriv (fun t' ↦ p0Ext (t' - sz.1, x - sz.2)) t =
        (1 / 2) * laplacian (p0 (t - sz.1)) (x - sz.2) := by
      have hd := ((hasDerivAt_p0 hts (x - sz.2)).comp t
        ((hasDerivAt_id t).sub_const sz.1)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hlt] with t' (ht' : sz.1 < t')
        change p0Ext (t' - sz.1, x - sz.2) = p0 (t' - sz.1) (x - sz.2)
        exact ite_eq_left (sub_pos.mpr ht'))
      simpa using hd.deriv
    have hlap_sz : laplacian (fun x' : Space d ↦ p0Ext (t - sz.1, x' - sz.2)) x =
        laplacian (p0 (t - sz.1)) (x - sz.2) := by
      rw [show (fun x' : Space d ↦ p0Ext (t - sz.1, x' - sz.2)) =
        fun x' ↦ p0 (t - sz.1) (x' - sz.2) by ext x'; exact ite_eq_left hts]
      simpa [sub_eq_add_neg] using
        congr_fun (TauCeti.laplacian_comp_add_right (p0 (t - sz.1)) (-sz.2)) x
    rw [hdt, hlap_sz, smul_eq_mul, smul_eq_mul]; ring
  · have hts : ¬0 < t - sz.1 := not_lt.mpr (sub_neg.mpr hgt).le
    have hdt : deriv (fun t' ↦ p0Ext (t' - sz.1, x - sz.2)) t = 0 :=
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hgt] with t' ht'
        exact ite_eq_right (not_lt.mpr (sub_neg.mpr ht').le))).deriv
    have hlap_sz : laplacian (fun x' : Space d ↦ p0Ext (t - sz.1, x' - sz.2)) x = 0 := by
      rw [show (fun x' : Space d ↦ p0Ext (t - sz.1, x' - sz.2)) = fun _ ↦ 0 by
        ext x'; exact ite_eq_right hts]; simp
    simp [hdt, hlap_sz]

/-- Classical exterior free heat equation (`\label{mpeq}`): when `v` vanishes outside
`closedBall 0 R₀`, `p(t, x, y)` satisfies `∂ₜ p(t, x, y) = (1/2) Δₓ p(t, x, y)` for all `t > 0`,
all `y`, and all `x` with `R₀ < ‖x‖`. -/
theorem hasDerivAt_dysonKernel_exterior {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M R₀ t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_supp : ∀ z, R₀ < ‖z‖ → v z = 0) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : R₀ < ‖x‖) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t' ↦ dysonKernel v t' x y)
      ((1 / 2) * laplacian (fun x' : EuclideanSpace ℝ (Fin d) ↦ dysonKernel v t x' y) x) t := by
  set T : ℝ := 2 * t; have hT : 0 < T := by positivity
  have htT : t < T := by dsimp [T]; linarith
  let μK : Measure ↥(duhamelBox d T R₀) := Measure.comap Subtype.val volume
  have hg_sub := integrable_dysonWeight_subtype hv hM hvM (R₀ := R₀) hT y
  let Wx : Set (Space d × (ℝ × Space d)) := {xq | xq.1 - xq.2.2 ≠ 0}
  have hWx_open : IsOpen Wx := isOpen_ne.preimage (continuous_fst.sub continuous_snd.snd)
  have hFx : ContDiffOn ℝ 2
      (fun xq : Space d × (ℝ × Space d) ↦ p0Ext (t - xq.2.1, xq.1 - xq.2.2)) Wx :=
    (contDiffOn_p0Ext.of_le (by simp)).comp
      ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_fst.sub (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ h ↦ h
  have hlap_D := TauCeti.laplacian_integral_smul_of_contDiffOn hg_sub continuous_subtype_val
    hWx_open hFx (x₀ := x) fun p ↦ norm_sub_ne_zero_of_lt hx p.property.2
  have hD_cd : ContDiffAt ℝ 2 (fun x' : Space d ↦ ∫ p : ↥(duhamelBox d T R₀),
      dysonWeight v y p.val • p0Ext (t - p.val.1, x' - p.val.2) ∂μK) x :=
    (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 2) hg_sub continuous_subtype_val
      hWx_open hFx (U := {x' | R₀ < ‖x'‖})
      fun _ hx' p ↦ norm_sub_ne_zero_of_lt hx' p.property.2).contDiffAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have hp0_cd : ContDiffAt ℝ 2 (fun x' : Space d ↦ p0 t (x' - y)) x :=
    (((TauCeti.contDiff_heatKernel (t / 2)).comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le
      le_top
  have hev_x : (fun x' : Space d ↦ dysonKernel v t x' y) =ᶠ[𝓝 x]
      (fun x' : Space d ↦ p0 t (x' - y)) + fun x' : Space d ↦ ∫ p : ↥(duhamelBox d T R₀),
        dysonWeight v y p.val • p0Ext (t - p.val.1, x' - p.val.2) ∂μK := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with x' hx'
    rw [Pi.add_apply, dysonKernel_eq_p0_add_duhamel hv hM hvM ht x' y,
      duhamel_eq_subtype_integral hv hM hvM hv_supp ht htT hx' y]
  have hlap_p0_shift : laplacian (fun x' : Space d ↦ p0 t (x' - y)) x = laplacian (p0 t) (x - y) :=
    by simpa [sub_eq_add_neg] using congr_fun (TauCeti.laplacian_comp_add_right (p0 t) (-y)) x
  have hlap_total : laplacian (fun x' : Space d ↦ dysonKernel v t x' y) x =
      laplacian (p0 t) (x - y) + ∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val •
        laplacian (fun x' : Space d ↦ p0Ext (t - p.val.1, x' - p.val.2)) x ∂μK := by
    rw [(laplacian_congr_nhds hev_x).self_of_nhds, hp0_cd.laplacian_add hD_cd, hlap_p0_shift,
      hlap_D]
  let Wt : Set (ℝ × (ℝ × Space d)) := {tq | x - tq.2.2 ≠ 0}
  have hWt_open : IsOpen Wt := isOpen_ne.preimage (continuous_const.sub continuous_snd.snd)
  have hFt : ContDiffOn ℝ 1
      (fun tq : ℝ × (ℝ × Space d) ↦ p0Ext (tq.1 - tq.2.1, x - tq.2.2)) Wt :=
    (contDiffOn_p0Ext.of_le (by simp)).comp
      ((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_const.sub (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ h ↦ h
  have hfderiv_t := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_sub continuous_subtype_val
    hWt_open hFt (x₀ := t) fun p ↦ norm_sub_ne_zero_of_lt hx p.property.2).hasDerivAt
  have hint_fderiv := TauCeti.integrable_smul_of_continuousOn hg_sub continuous_subtype_val
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hFt) hWt_open).continuousOn
    (x := t) fun p ↦ norm_sub_ne_zero_of_lt hx p.property.2
  rw [show (∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val •
        fderiv ℝ (fun t' ↦ p0Ext (t' - p.val.1, x - p.val.2)) t ∂μK) 1 =
      ∫ p : ↥(duhamelBox d T R₀), dysonWeight v y p.val •
        deriv (fun t' ↦ p0Ext (t' - p.val.1, x - p.val.2)) t ∂μK by
    rw [ContinuousLinearMap.integral_apply hint_fderiv]; congr 1 with p] at hfderiv_t
  rw [hlap_total, mul_add]
  refine ((hasDerivAt_p0 ht (x - y)).add
    ((duhamel_deriv_eq_half_laplacian hv hM hvM hT x y) ▸ hfderiv_t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht htT] with t' ht'
  simp only [Pi.add_apply]; rw [dysonKernel_eq_p0_add_duhamel hv hM hvM ht'.1 x y,
    duhamel_eq_subtype_integral hv hM hvM hv_supp ht'.1 ht'.2 hx y]

/-- **Exterior parabolic comparison theorem** (powering `\label{apos}`, line 568): if `v` is
measurable, bounded (`|v z| ≤ M`), and vanishes outside `closedBall 0 R₀` with `0 ≤ R₀ < R`, and
`0 < c ≤ exp(-M)` satisfies `c p₀(t, x - y) ≤ p(t, x, y)` on the sphere `‖x‖ = R` for all `t > 0`,
then `c p₀(t, x - y) ≤ p(t, x, y)` holds throughout the exterior `{x | R ≤ ‖x‖}` for all `t > 0`.
-/
theorem dysonKernel_ge_mul_p0_exterior {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M R₀ R c : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (_hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R)
    (hv_supp : ∀ z, R₀ < ‖z‖ → v z = 0) {y : EuclideanSpace ℝ (Fin d)}
    (hc0 : 0 < c) (hcM : c ≤ Real.exp (-M))
    (hbdry : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      c * p0 t (x - y) ≤ dysonKernel v t x y)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : R ≤ ‖x₀‖) :
    c * p0 t₀ (x₀ - y) ≤ dysonKernel v t₀ x₀ y := by
  by_contra hlt; push Not at hlt
  set δ₀ : ℝ := c * p0 t₀ (x₀ - y) - dysonKernel v t₀ x₀ y
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hlt
  set ε₁ : ℝ := min (1 / 2) (t₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (half_pos ht₀)
  have hε₁_le1 : ε₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε₁_lt : ε₁ < t₀ := (min_le_right _ _).trans_lt (half_lt_self ht₀)
  set η : ℝ := δ₀ / (2 * (t₀ - ε₁ + 1)); have hη : 0 < η := div_pos hδ₀ (by linarith)
  set C₀ : ℝ := (Real.exp (M * t₀) + c) * (2 * Real.pi * ε₁) ^ (-(d : ℝ) / 2)
  have hC₀ : 0 < C₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  set Rinf : ℝ := max (max R ‖x₀‖ + 1) (‖y‖ + Real.sqrt (2 * t₀ * (2 * C₀ / η)))
  have hx₀_lt_Rinf : ‖x₀‖ < Rinf :=
    (lt_of_le_of_lt (le_max_right R ‖x₀‖) (lt_add_one _)).trans_le (le_max_left _ _)
  let w : ℝ × Space d → ℝ := fun q ↦
    dysonKernel v q.1 q.2 y - c * p0 q.1 (q.2 - y) + η * (q.1 - ε₁ + 1)
  let Kx : Set (Space d) := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ Rinf}
  let Q : Set (ℝ × Space d) := Icc ε₁ t₀ ×ˢ Kx
  have hKx_comp : IsCompact Kx := by
    rw [show Kx = closedBall 0 Rinf ∩ {x | R ≤ ‖x‖} by ext x; simp [Kx, and_comm]]
    exact (isCompact_closedBall 0 Rinf).inter_right (isClosed_le continuous_const continuous_norm)
  have hq₀Q : (t₀, x₀) ∈ Q := ⟨⟨hε₁_lt.le, le_rfl⟩, hx₀, hx₀_lt_Rinf.le⟩
  have hw_cont : ContinuousOn w Q :=
    (((continuousOn_dysonKernel hv hM hvM).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun (q : ℝ × Space d) (hq : q ∈ Q) ↦ hε₁_pos.trans_le hq.1.1).sub
      (continuousOn_const.mul (continuousOn_p0_pair.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun (q : ℝ × Space d) (hq : q ∈ Q) ↦ hε₁_pos.trans_le hq.1.1))).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).add
        continuous_const)).continuousOn
  obtain ⟨qstar, hqstarQ, hminQ⟩ :=
    (isCompact_Icc.prod hKx_comp).exists_isMinOn ⟨(t₀, x₀), hq₀Q⟩ hw_cont
  have hw_lt : w qstar < η / 2 := by
    have hle : w qstar ≤ w (t₀, x₀) := hminQ hq₀Q
    have hw_q₀ : w (t₀, x₀) = -δ₀ / 2 := by
      dsimp only [w, δ₀, η]; have : t₀ - ε₁ + 1 ≠ 0 := by linarith
      field_simp; ring
    linarith [half_pos hη]
  have htstar_gt : ε₁ < qstar.1 := by
    refine lt_of_le_of_ne hqstarQ.1.1 fun heq ↦ ?_
    have hlb := exp_mul_p0_le_dysonKernel hv hM hvM (fun z ↦ (abs_le.mp (hvM z)).1) hε₁_pos
      qstar.2 y
    have hexp : c ≤ Real.exp (-M * ε₁) := hcM.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hge := (mul_le_mul_of_nonneg_right hexp (p0_pos hε₁_pos (qstar.2 - y)).le).trans hlb
    have hw_init : η ≤ w qstar := by dsimp only [w]; rw [← heq]; linarith
    linarith
  have hxstar_gt : R < ‖qstar.2‖ := by
    refine lt_of_le_of_ne hqstarQ.2.1 fun heq ↦ ?_
    have hge := hbdry qstar.1 (hε₁_pos.trans htstar_gt) qstar.2 heq.symm
    have hw_bdry : η ≤ w qstar := by dsimp only [w]; nlinarith
    linarith
  have hxstar_lt : ‖qstar.2‖ < Rinf := by
    refine lt_of_le_of_ne hqstarQ.2.2 fun heq ↦ ?_
    have htstar_pos : 0 < qstar.1 := hε₁_pos.trans htstar_gt
    have hRinf_lb : ‖y‖ + Real.sqrt (2 * t₀ * (2 * C₀ / η)) ≤ ‖qstar.2‖ := heq ▸ le_max_right _ _
    have hsq_lb : 2 * t₀ * (2 * C₀ / η) ≤ ‖qstar.2 - y‖ ^ 2 := by
      calc 2 * t₀ * (2 * C₀ / η)
          = (Real.sqrt (2 * t₀ * (2 * C₀ / η))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (‖qstar.2‖ - ‖y‖) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
        _ ≤ ‖qstar.2 - y‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (2 * t₀ * (2 * C₀ / η))])
              (by linarith [norm_sub_norm_le qstar.2 y]) 2
    set A : ℝ := ‖qstar.2 - y‖ ^ 2 / (2 * t₀)
    have hA_lb : 2 * C₀ / η ≤ A := by dsimp only [A]; rwa [le_div_iff₀ (by positivity), mul_comm]
    have hexp_A : Real.exp (-A) ≤ η / (2 * C₀) := by
      rw [Real.exp_neg]
      calc (Real.exp A)⁻¹ ≤ (1 + A)⁻¹ :=
            inv_anti₀ (by linarith [show 0 < 2 * C₀ / η by positivity])
              (by linarith [Real.add_one_le_exp A])
        _ ≤ (2 * C₀ / η)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = η / (2 * C₀) := inv_div _ _
    have hp0_decay : p0 qstar.1 (qstar.2 - y) ≤
        (2 * Real.pi * ε₁) ^ (-(d : ℝ) / 2) * Real.exp (-A) := by
      rw [p0_eq]; refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)
      · rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left htstar_gt.le (by positivity)) (by positivity))
      · refine Real.exp_le_exp.mpr ?_; dsimp only [A]; rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hqstarQ.1.2])
    have habs_diff : |dysonKernel v qstar.1 qstar.2 y - c * p0 qstar.1 (qstar.2 - y)| ≤ η / 2 := by
      have hk := abs_dysonKernel_le_exp_mul_p0 hv hM hvM htstar_pos qstar.2 y
      have hexp_M : Real.exp (M * qstar.1) ≤ Real.exp (M * t₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqstarQ.1.2 hM)
      calc |dysonKernel v qstar.1 qstar.2 y - c * p0 qstar.1 (qstar.2 - y)|
          ≤ |dysonKernel v qstar.1 qstar.2 y| + |c * p0 qstar.1 (qstar.2 - y)| := abs_sub _ _
        _ ≤ (Real.exp (M * t₀) + c) * p0 qstar.1 (qstar.2 - y) := by
            rw [abs_mul, abs_of_pos hc0, abs_of_pos (p0_pos htstar_pos (qstar.2 - y))]
            linarith [hk.trans (mul_le_mul_of_nonneg_right hexp_M
              (p0_pos htstar_pos (qstar.2 - y)).le)]
        _ ≤ C₀ * Real.exp (-A) := by
            dsimp only [C₀]; linarith [mul_le_mul_of_nonneg_left hp0_decay
              (show 0 ≤ Real.exp (M * t₀) + c by positivity), show (Real.exp (M * t₀) + c) *
                ((2 * Real.pi * ε₁) ^ (-(d : ℝ) / 2) * Real.exp (-A)) =
                (Real.exp (M * t₀) + c) * (2 * Real.pi * ε₁) ^ (-(d : ℝ) / 2) * Real.exp (-A) by
                ring]
        _ ≤ C₀ * (η / (2 * C₀)) := mul_le_mul_of_nonneg_left hexp_A hC₀.le
        _ = η / 2 := by field_simp
    have hw_far : η / 2 ≤ w qstar := by dsimp only [w]; nlinarith [(abs_le.mp habs_diff).1]
    linarith
  have htstar_pos : 0 < qstar.1 := hε₁_pos.trans htstar_gt
  have hxstar_R₀ : R₀ < ‖qstar.2‖ := hR₀R.trans hxstar_gt
  have hloc_min_x : IsLocalMin (fun x ↦ w (qstar.1, x)) qstar.2 := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hxstar_gt, hxstar_lt⟩] with x hx
    exact hminQ ⟨hqstarQ.1, hx.1.le, hx.2.le⟩
  let f₁ : Space d → ℝ := fun x ↦ dysonKernel v qstar.1 x y
  let f₀ : Space d → ℝ := fun x' ↦ p0 qstar.1 (x' - y)
  let f₂ : Space d → ℝ := c • f₀; let f₃ : Space d → ℝ := fun _ ↦ η * (qstar.1 - ε₁ + 1)
  have hcd_d := contDiffAt_dysonKernel_exterior hv hM hvM hv_supp htstar_pos hxstar_R₀ y
  have hp0_s : ContDiffAt ℝ 2 f₀ qstar.2 :=
    (((TauCeti.contDiff_heatKernel (qstar.1 / 2)).comp
      (contDiff_id.sub contDiff_const)).contDiffAt).of_le le_top
  have hcd_cp0 : ContDiffAt ℝ 2 f₂ qstar.2 := contDiffAt_const.smul hp0_s
  have heq_w : (fun x ↦ w (qstar.1, x)) = (f₁ - f₂) + f₃ := by
    ext x; simp [w, f₁, f₂, f₀, f₃, smul_eq_mul]
  have hcd_w : ContDiffAt ℝ 2 (fun x ↦ w (qstar.1, x)) qstar.2 := by
    rw [heq_w]; exact (hcd_d.sub hcd_cp0).add contDiffAt_const
  have hlap_nn := TauCeti.laplacian_nonneg_of_isLocalMin hcd_w hloc_min_x
  have hadd_lap : Δ ((f₁ - f₂) + f₃) qstar.2 = Δ (f₁ - f₂) qstar.2 + Δ f₃ qstar.2 :=
    (hcd_d.sub hcd_cp0).laplacian_add (contDiffAt_const (c := η * (qstar.1 - ε₁ + 1)))
  have hlap_w : laplacian (fun x ↦ w (qstar.1, x)) qstar.2 =
      laplacian f₁ qstar.2 - c * laplacian (p0 qstar.1) (qstar.2 - y) := by
    rw [heq_w, hadd_lap, hcd_d.laplacian_sub hcd_cp0, show f₂ = c • f₀ from rfl,
      laplacian_smul c hp0_s, show f₃ = fun _ : Space d ↦ η * (qstar.1 - ε₁ + 1) from rfl,
      laplacian_const, Pi.zero_apply, add_zero, smul_eq_mul]
    congr 2; simpa [f₀, sub_eq_add_neg] using
      congr_fun (TauCeti.laplacian_comp_add_right (p0 qstar.1) (-y)) qstar.2
  let Dval : ℝ := (1 / 2) * laplacian (fun x ↦ w (qstar.1, x)) qstar.2 + η
  have hderiv_w : HasDerivAt (fun t ↦ w (t, qstar.2)) Dval qstar.1 := by
    have hd3 : HasDerivAt (fun t : ℝ ↦ η * (t - ε₁ + 1)) η qstar.1 := by
      simpa using (((hasDerivAt_id qstar.1).sub_const ε₁).add_const (1 : ℝ)).const_mul η
    refine (((hasDerivAt_dysonKernel_exterior hv hM hvM hv_supp htstar_pos hxstar_R₀ y).sub
      ((hasDerivAt_p0 htstar_pos (qstar.2 - y)).const_mul c)).add hd3).congr_deriv ?_
    dsimp only [Dval, f₁]; rw [hlap_w]; ring
  have hDval_nonpos : Dval ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv_w).mono_left
      (nhdsLT_le_nhdsNE qstar.1)) ?_
    filter_upwards [Ioo_mem_nhdsLT htstar_gt] with t ht; rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hminQ ⟨⟨ht.1.le, ht.2.le.trans hqstarQ.1.2⟩, hqstarQ.2⟩))
      (sub_nonpos.mpr ht.2.le)
  dsimp only [Dval] at hDval_nonpos; linarith

end ExteriorHeatEquationAndComparison

end Papers.arxiv_2106_13307
