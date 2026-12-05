module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2104_10837.ContinuumOperator

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Frontier

/-!
# Local Kernel Integral and Second-Moment Estimates

Local first-moment, second-moment, and $L^2$ variance estimates for scaled radial kernels
$\varepsilon^{-d} \eta(\|x - y\|/\varepsilon)$ over open domains $\Omega \subseteq \mathbb{R}^d$,
supporting the discrete-to-continuum operator convergence analysis of Matthew Thorpe and Bao Wang,
*Robust Certification for Laplace Learning on Geometric Graphs* (arXiv:2104.10837v1, Appendix A).

## Main declarations

* `Papers.arxiv_2104_10837.ball_subset_of_le_infDist_frontier`: interior ball containment up to
  the distance to `frontier Ω`.
* `abs_integral_kernel_mul_rho_sub_le_of_bounds`, `abs_integral_kernel_mul_rho_sub_le`,
  `abs_integral_kernel_mul_rho_sub_le_of_infDist_ge`: local kernel mass integral estimates.
* `abs_integral_kernel_mul_coord_mul_rho_sub_le_of_bounds`,
  `abs_integral_kernel_mul_coord_mul_rho_sub_le`,
  `abs_integral_kernel_mul_coord_mul_rho_sub_le_of_infDist_ge`: local first-moment coordinate
  estimates against $\varepsilon^2 \sigma_\eta \partial_k \rho(x)$.
* `abs_integral_kernel_mul_coord_sq_mul_rho_sub_le_of_bounds`,
  `abs_integral_kernel_mul_coord_sq_mul_rho_sub_le`: local second-moment coordinate estimates.
* `integral_kernel_sq_mul_rho_le`, `integral_kernel_mul_coord_sq_mul_rho_le`,
  `integral_kernel_mul_coord_mul_coord_sq_mul_rho_le`: $L^2$ second-moment upper bounds on $\Omega$.

## Source correspondence

* Appendix A: local kernel integral and variance estimates (mass, first-moment, and second-moment
  estimates near and away from $\partial\Omega$).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory Metric Set
open scoped ContDiff Pointwise

private lemma eta_le_zero_of_antitoneOn {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : η t ≤ η 0 :=
  hη_anti (by simp) ht ht

private lemma integrableOn_of_aestronglyMeasurable_of_bound {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_bdd : Bornology.IsBounded s) (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    {C : ℝ} (hf_bd : ∀ y ∈ s, |f y| ≤ C) (hs_meas : MeasurableSet s) :
    IntegrableOn f s := by
  have : Fact (volume s < ⊤) := ⟨hs_bdd.measure_lt_top⟩
  refine ⟨hf_meas, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [ae_restrict_mem hs_meas] with y hy
  simpa [Real.norm_eq_abs] using hf_bd y hy

private lemma abs_rho_le_of_iterated_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hρ_bd : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    (∀ y ∈ Ω, |ρ y| ≤ max M 0) ∧ (∀ y ∈ Ω, ‖fderiv ℝ ρ y‖ ≤ max M 0) :=
  ⟨fun y hy ↦ by
    have h0 := hρ_bd 0 (Nat.zero_le _) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0; exact h0.trans (le_max_left M 0),
   fun y hy ↦ by
    have h1 := hρ_bd 1 le_rfl y hy
    rw [norm_iteratedFDeriv_one] at h1; exact h1.trans (le_max_left M 0)⟩

/-! ### Geometric ball containment, scaling, and annulus helpers -/

/-- Any open ball around `x ∈ Ω` of radius at most `Metric.infDist x (frontier Ω)` is
contained in `Ω`. -/
theorem ball_subset_of_le_infDist_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {R : ℝ}
    (hR : R ≤ Metric.infDist x (frontier Ω)) :
    Metric.ball x R ⊆ Ω := by
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [Metric.ball_eq_empty.mpr hR0]
  have hdisj : Disjoint (Metric.ball x R) (frontier Ω) := by
    rw [Set.disjoint_left]; intro y hy; rw [Metric.mem_ball, dist_comm] at hy
    exact Metric.notMem_of_dist_lt_infDist (hy.trans_le hR)
  rcases (convex_ball x R).isPreconnected.subset_interior_or_subset_compl_closure hdisj with
      hsub | hsub
  · simpa [hΩ_open.interior_eq] using hsub
  · exact absurd (subset_closure hx) (hsub (Metric.mem_ball_self hR0))

private lemma setIntegral_ball_rescale {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) (R : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in Metric.ball x (ε * R), (ε ^ d)⁻¹ * g y =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g (x + ε • z) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.addLeft x).toMeasurableEquiv
  have hpre : e ⁻¹' Metric.ball x (ε * R) = Metric.ball 0 (ε * R) := by
    ext w; simp [e, Metric.mem_ball, dist_eq_norm]
  have htrans : ∫ y in Metric.ball x (ε * R), (ε ^ d)⁻¹ * g y =
      ∫ w in Metric.ball 0 (ε * R), (ε ^ d)⁻¹ * g (x + w) := by
    simpa [e, hpre] using ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      x).setIntegral_preimage_emb e.measurableEmbedding (fun y ↦ (ε ^ d)⁻¹ * g y)
      (Metric.ball x (ε * R))).symm
  have hsmul : ε • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R = Metric.ball 0 (ε * R) := by
    rw [smul_ball hε.ne' 0 R, smul_zero, Real.norm_of_nonneg hε.le]
  have hdil := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun w ↦ g (x + w)) (Metric.ball 0 R) hε
  rw [finrank_euclideanSpace_fin, hsmul, smul_eq_mul, ← integral_const_mul] at hdil
  exact htrans.trans hdil.symm

private lemma norm_sub_add_smul_div {d : ℕ} (x z : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) : ‖x - (x + ε • z)‖ / ε = ‖z‖ := by
  rw [show x - (x + ε • z) = -(ε • z) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
  field_simp [hε.ne']

private lemma abs_coord_sub_le_of_mem_ball {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hy : y ∈ Metric.ball x R) (k : Fin d) : |y k - x k| ≤ R :=
  (PiLp.norm_apply_le (y - x) k).trans (Metric.mem_ball.mp hy).le

private lemma integrableOn_kernel_ball {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε))
      (Metric.ball x (2 * ε)) := by
  refine integrableOn_of_aestronglyMeasurable_of_bound Metric.isBounded_ball
    (measurable_const.mul (measurable_eta_dist hη_anti x hε.le)).aestronglyMeasurable
    (C := (ε ^ d)⁻¹ * η 0) (fun y _ ↦ ?_) measurableSet_ball
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))
    (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le)))]
  exact mul_le_mul_of_nonneg_left
    (eta_le_zero_of_antitoneOn hη_anti (div_nonneg (norm_nonneg _) hε.le))
    (inv_nonneg.mpr (pow_nonneg hε.le d))

private lemma integral_ball_kernel_eq {d : ℕ} (η : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in Metric.ball x (2 * ε), (ε ^ d)⁻¹ * η (‖x - y‖ / ε) = etaMassConst (d := d) η := by
  have h1 := setIntegral_ball_rescale x hε 2 (fun y ↦ η (‖x - y‖ / ε))
  have h2 : (fun z : EuclideanSpace ℝ (Fin d) ↦ η (‖x - (x + ε • z)‖ / ε)) =
      fun z ↦ η ‖z‖ := funext fun z ↦ by rw [norm_sub_add_smul_div x z hε]
  rw [mul_comm 2 ε, h1, h2, etaMassConst_def]

private lemma integrableOn_eta_mul_coord_ball {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0)) (k : Fin d) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖ * z k) (Metric.ball 0 2) := by
  refine integrableOn_of_aestronglyMeasurable_of_bound Metric.isBounded_ball
    ((measurable_eta_norm hη_anti).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable).aestronglyMeasurable
    (C := η 0 * 2) (fun z hz ↦ ?_) measurableSet_ball
  have hz2 : |z k| ≤ 2 := (PiLp.norm_apply_le z k).trans (mem_ball_zero_iff.mp hz).le
  rw [abs_mul, abs_of_nonneg (hη_nonneg _ (norm_nonneg z))]
  exact mul_le_mul (eta_le_zero_of_antitoneOn hη_anti (norm_nonneg z)) hz2 (abs_nonneg _)
    (hη_nonneg 0 le_rfl)

private lemma integrableOn_eta_mul_coord_prod_ball {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0)) (k m : Fin d) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖ * (z k * z m)) (Metric.ball 0 2) := by
  refine integrableOn_of_aestronglyMeasurable_of_bound Metric.isBounded_ball
    ((measurable_eta_norm hη_anti).mul (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m))).measurable).aestronglyMeasurable
    (C := η 0 * 4) (fun z hz ↦ ?_) measurableSet_ball
  have hzk : |z k| ≤ 2 := (PiLp.norm_apply_le z k).trans (mem_ball_zero_iff.mp hz).le
  have hzm : |z m| ≤ 2 := (PiLp.norm_apply_le z m).trans (mem_ball_zero_iff.mp hz).le
  rw [abs_mul, abs_of_nonneg (hη_nonneg _ (norm_nonneg z)), abs_mul]
  exact mul_le_mul (eta_le_zero_of_antitoneOn hη_anti (norm_nonneg z))
    ((mul_le_mul hzk hzm (abs_nonneg _) zero_le_two).trans_eq (by norm_num))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hη_nonneg 0 le_rfl)

private lemma volumeReal_ball_sdiff_ball_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r)) ≤
      (d : ℝ) * (2 * ε) ^ (d - 1) * r *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  have hpos1 : 0 < 2 * ε := by linarith
  have hpos2 : 0 < 2 * ε - r := by linarith
  have hsub : Metric.ball x (2 * ε - r) ⊆ Metric.ball x (2 * ε) :=
    Metric.ball_subset_ball (by linarith)
  have hsdiff : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball x (2 * ε)) -
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball x (2 * ε - r)) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        Metric.isBounded_ball.measure_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) Metric.isBounded_ball.measure_lt_top.ne]
  have hvol_eq : ∀ {R : ℝ}, 0 < R → (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball x R) = R ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := fun hR ↦ by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), measureReal_def]
  rw [hsdiff, hvol_eq hpos1, hvol_eq hpos2, ← sub_mul]
  have hpow : (2 * ε) ^ d - (2 * ε - r) ^ d ≤ (d : ℝ) * (2 * ε) ^ (d - 1) * r := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have hgeom : (2 * ε) ^ (k + 1) - (2 * ε - r) ^ (k + 1) =
          r * ∑ i ∈ Finset.range (k + 1), (2 * ε) ^ i * (2 * ε - r) ^ (k - i) := by
        simpa [sub_sub_cancel] using
          ((Commute.all (2 * ε) (2 * ε - r)).mul_geom_sum₂ (k + 1)).symm
      have hsum : ∑ i ∈ Finset.range (k + 1), (2 * ε) ^ i * (2 * ε - r) ^ (k - i) ≤
          ((k + 1 : ℕ) : ℝ) * (2 * ε) ^ k :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hpos2.le (sub_le_self _ hr0) _) (pow_nonneg hpos1.le _)).trans_eq (by
            have hc : ∀ i ∈ Finset.range (k + 1), (2 * ε) ^ i * (2 * ε) ^ (k - i) = (2 * ε) ^ k :=
              fun i hi ↦ by
                have := Finset.mem_range.mp hi; rw [← pow_add, show i + (k - i) = k by omega]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [hgeom]
      exact (mul_le_mul_of_nonneg_left hsum hr0).trans_eq (by rw [Nat.succ_sub_one]; ring)
  exact mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg

private lemma inv_pow_mul_annulus_vol_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2) :
    (ε ^ d)⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r)) ≤
      (d : ℝ) * 2 ^ (d - 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
  refine (mul_le_mul_of_nonneg_left (volumeReal_ball_sdiff_ball_le x hε hr0 hr1)
    (inv_nonneg.mpr (pow_nonneg hε.le d))).trans_eq ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_sub_one, mul_pow, pow_succ]; field_simp [hε.ne']

private lemma abs_setIntegral_annulus_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ε r A : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2) (hA : 0 ≤ A)
    {S : Set (EuclideanSpace ℝ (Fin d))} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_sub : S ⊆ Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r))
    (hG : ∀ y ∈ S, |G y| ≤ (ε ^ d)⁻¹ * A) :
    |∫ y in S, G y| ≤ A * (d : ℝ) * 2 ^ (d - 1) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
  have hS_vol : volume S < ⊤ :=
    (Metric.isBounded_ball.subset (hS_sub.trans Set.sdiff_subset)).measure_lt_top
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (f := G)
    (C := (ε ^ d)⁻¹ * A) hS_vol (fun y hy ↦ by simpa [Real.norm_eq_abs] using hG y hy)
  have hvol_mono : (volume : Measure (EuclideanSpace ℝ (Fin d))).real S ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r)) :=
    measureReal_mono hS_sub (Metric.isBounded_ball.subset Set.sdiff_subset).measure_lt_top.ne
  rw [Real.norm_eq_abs] at hnorm
  calc |∫ y in S, G y|
      ≤ (ε ^ d)⁻¹ * A * (volume : Measure (EuclideanSpace ℝ (Fin d))).real S := hnorm
    _ ≤ (ε ^ d)⁻¹ * A * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r)) := by gcongr
    _ ≤ A * (d : ℝ) * 2 ^ (d - 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
        rw [mul_assoc A]
        exact ((mul_le_mul_of_nonneg_left (inv_pow_mul_annulus_vol_le x hε hr0 hr1)
          hA).trans_eq' (by ring)).trans_eq (by ring)

private lemma integrableOn_kernel_mul {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (x : EuclideanSpace ℝ (Fin d)) {ε W M : ℝ} (hε : 0 < ε) (hW : 0 ≤ W)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Metric.ball x (2 * ε))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : Continuous w) (hp_meas : AEStronglyMeasurable p (volume.restrict s))
    (hw_bd : ∀ y ∈ s, |w y| ≤ W) (hp_bd : ∀ y ∈ s, |p y| ≤ M) :
    IntegrableOn (fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y) s := by
  refine integrableOn_of_aestronglyMeasurable_of_bound (Metric.isBounded_ball.subset hs_sub)
    (((measurable_const.mul (measurable_eta_dist hη_anti x hε.le)).mul
      hw_cont.measurable).aestronglyMeasurable.mul hp_meas)
    (C := (ε ^ d)⁻¹ * η 0 * W * M) (fun y hy ↦ ?_) hs_meas
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)),
    abs_of_nonneg (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le))]
  have hker : (ε ^ d)⁻¹ * η (‖x - y‖ / ε) ≤ (ε ^ d)⁻¹ * η 0 := mul_le_mul_of_nonneg_left
    (eta_le_zero_of_antitoneOn hη_anti (div_nonneg (norm_nonneg _) hε.le)) (by positivity)
  have hη0 := hη_nonneg 0 le_rfl
  exact mul_le_mul (mul_le_mul hker (hw_bd y hy) (abs_nonneg _) (by positivity))
    (hp_bd y hy) (abs_nonneg _) (by positivity)

private lemma abs_kernel_mul_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    {x y : EuclideanSpace ℝ (Fin d)} {ε w v W M : ℝ} (hε : 0 < ε) (hW : 0 ≤ W)
    (hw : |w| ≤ W) (hv : |v| ≤ M) :
    |(ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w * v| ≤ (ε ^ d)⁻¹ * (η 0 * W * M) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)),
    abs_of_nonneg (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le)), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hε.le d))
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul (eta_le_zero_of_antitoneOn hη_anti (div_nonneg (norm_nonneg _)
    hε.le)) hw (abs_nonneg _) (hη_nonneg 0 le_rfl)) hv (abs_nonneg _)
    (mul_nonneg (hη_nonneg 0 le_rfl) hW)

private lemma abs_integral_kernel_split_le {d : ℕ} {η : ℝ → ℝ}
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2)
    (hdist : 2 * ε - r ≤ Metric.infDist x (frontier Ω))
    {w p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : IntegrableOn (fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y)
      (Ω ∩ Metric.ball x (2 * ε)))
    (hq_int : IntegrableOn (fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * q y)
      (Metric.ball x (2 * ε)))
    {T : ℝ} (hT : ∫ y in Metric.ball x (2 * ε), (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * q y = T)
    {E_in A_ann : ℝ} (hA : 0 ≤ A_ann)
    (hE_in : |∫ y in Metric.ball x (2 * ε - r),
        ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y -
          (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * q y)| ≤ E_in)
    (hp_ann : ∀ y ∈ (Ω ∩ Metric.ball x (2 * ε)) \ Metric.ball x (2 * ε - r),
      |(ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y| ≤ (ε ^ d)⁻¹ * A_ann)
    (hq_ann : ∀ y ∈ Metric.ball x (2 * ε) \ Metric.ball x (2 * ε - r),
      |(ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * q y| ≤ (ε ^ d)⁻¹ * A_ann) :
    |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y) - T| ≤
      E_in + 2 * A_ann * (d : ℝ) * 2 ^ (d - 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
  let B₁ := Metric.ball x (2 * ε - r); let B₂ := Metric.ball x (2 * ε)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * p y
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w y * q y
  have hB₁_sub_Ω : B₁ ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx hdist
  have hB₁_sub_B₂ : B₁ ⊆ B₂ := Metric.ball_subset_ball (by linarith)
  have hB₁_sub_inter : B₁ ⊆ Ω ∩ B₂ := Set.subset_inter hB₁_sub_Ω hB₁_sub_B₂
  have hΩ_eq : ∫ y in Ω, F y = ∫ y in Ω ∩ B₂, F y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ_open.measurableSet Set.inter_subset_left
      fun y hy ↦ by simp [F, eta_dist_eq_zero_of_notMem_ball hη_zero hε (fun h ↦ hy.2 ⟨hy.1, h⟩)]
  have hdiff : (∫ y in Ω, F y) - T =
      (∫ y in B₁, (F y - P y)) + ((∫ y in (Ω ∩ B₂) \ B₁, F y) - ∫ y in B₂ \ B₁, P y) := by
    rw [hΩ_eq, ← hT, setIntegral_sdiff measurableSet_ball hp_int hB₁_sub_inter,
      setIntegral_sdiff measurableSet_ball hq_int hB₁_sub_B₂,
      integral_sub (hp_int.mono_set hB₁_sub_inter) (hq_int.mono_set hB₁_sub_B₂)]
    dsimp only [F, P, B₁, B₂]; ring
  have hbd1 := abs_setIntegral_annulus_le x hε hr0 hr1 hA
    (Set.sdiff_subset_sdiff_left Set.inter_subset_right) hp_ann
  have hbd2 := abs_setIntegral_annulus_le x hε hr0 hr1 hA Subset.rfl hq_ann
  rw [hdiff]
  calc |(∫ y in B₁, (F y - P y)) + ((∫ y in (Ω ∩ B₂) \ B₁, F y) - ∫ y in B₂ \ B₁, P y)|
      ≤ |∫ y in B₁, (F y - P y)| + (|∫ y in (Ω ∩ B₂) \ B₁, F y| + |∫ y in B₂ \ B₁, P y|) :=
        (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ E_in + 2 * A_ann * (d : ℝ) * 2 ^ (d - 1) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
        linarith

private lemma abs_integral_kernel_sub_le_of_pointwise {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Metric.ball x (2 * ε)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IntegrableOn f S) (hg_int : IntegrableOn g S) {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ y ∈ S, |f y - g y| ≤ K * ((ε ^ d)⁻¹ * η (‖x - y‖ / ε))) :
    |∫ y in S, (f y - g y)| ≤ K * etaMassConst (d := d) η := by
  have hker_int := integrableOn_kernel_ball hη_nonneg hη_anti x hε
  calc |∫ y in S, (f y - g y)| ≤ ∫ y in S, |f y - g y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in S, K * ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) :=
        setIntegral_mono_on (hf_int.sub hg_int).abs ((hker_int.mono_set hS_sub).const_mul _)
          hS_meas hpt
    _ ≤ ∫ y in Metric.ball x (2 * ε), K * ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) :=
        setIntegral_mono_set (hker_int.const_mul _) (Eventually.of_forall fun y ↦
          mul_nonneg hK (mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))
            (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le))))
          (Eventually.of_forall fun _ h ↦ hS_sub h)
    _ = K * etaMassConst (d := d) η := by rw [integral_const_mul, integral_ball_kernel_eq η x hε]

/-! ### Local kernel expectation and second-moment bounds on $\Omega$ -/

/-- Local mass integral estimate (explicit bound):
$\left|\int_\Omega \varepsilon^{-d}\eta(\|x-y\|/\varepsilon)\rho(y)\,dy - C_\eta \rho(x)\right|
\le C (\varepsilon + r/\varepsilon)$ for $\mathrm{dist}(x, \partial\Omega) \ge 2\varepsilon - r$.
-/
theorem abs_integral_kernel_mul_rho_sub_le_of_bounds {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ M₁ : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ₀ : ∀ y ∈ Ω, |ρ y| ≤ M₀) (hρ₁ : ∀ y ∈ Ω, ‖fderiv ℝ ρ y‖ ≤ M₁)
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hdist : 2 * ε - r ≤ Metric.infDist x (frontier Ω)) :
    |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ρ y) - etaMassConst (d := d) η * ρ x| ≤
      2 * etaMassConst (d := d) η * M₁ * ε +
        2 * η 0 * M₀ * (d : ℝ) * 2 ^ (d - 1) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * (r / ε) := by
  let B₁ := Metric.ball x (2 * ε - r); let B₂ := Metric.ball x (2 * ε)
  have hB₁_sub_Ω : B₁ ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx hdist
  have hB₁_sub_B₂ : B₁ ⊆ B₂ := Metric.ball_subset_ball (by linarith)
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hρ₀ x hx)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hρ₁ x hx)
  have hp_int := integrableOn_kernel_mul hη_nonneg hη_anti x hε zero_le_one
    (hΩ_open.measurableSet.inter measurableSet_ball) Set.inter_subset_right
    (fun _ ↦ (1 : ℝ)) continuous_const
    ((hρ_cd.continuousOn.mono Set.inter_subset_left).aestronglyMeasurable
      (hΩ_open.measurableSet.inter measurableSet_ball))
    (fun _ _ ↦ by norm_num) (fun y hy ↦ hρ₀ y hy.1)
  have hq_int := integrableOn_kernel_mul hη_nonneg hη_anti x hε zero_le_one
    measurableSet_ball Subset.rfl (fun _ ↦ (1 : ℝ)) continuous_const
    aestronglyMeasurable_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ hρ₀ x hx)
  have hq_eq : ∫ y in B₂, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (1 : ℝ) * ρ x =
      etaMassConst (d := d) η * ρ x := by
    simp_rw [mul_one, integral_mul_const]; rw [integral_ball_kernel_eq η x hε]
  have hE_in : |∫ y in B₁, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * 1 * ρ y -
      (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * 1 * ρ x)| ≤ 2 * etaMassConst (d := d) η * M₁ * ε := by
    refine (abs_integral_kernel_sub_le_of_pointwise hη_nonneg hη_anti hε measurableSet_ball
      hB₁_sub_B₂ (hp_int.mono_set (Set.subset_inter hB₁_sub_Ω hB₁_sub_B₂))
      (hq_int.mono_set hB₁_sub_B₂) (K := 2 * M₁ * ε) (by positivity) fun y hy ↦ ?_).trans_eq
      (by ring)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦
      hB₁_sub_Ω ((convex_ball x (2 * ε - r)).add_smul_sub_mem
        (Metric.mem_ball_self (by linarith)) hy ht)
    have hlip : |ρ y - ρ x| ≤ M₁ * ‖y - x‖ := by
      simpa using abs_sub_le_of_fderiv_bound hΩ_open hρ_cd hseg fun t ht ↦ hρ₁ _ (hseg t ht)
    have hy_dist : ‖y - x‖ ≤ 2 * ε := (Metric.mem_ball.mp (hB₁_sub_B₂ hy)).le
    have hker0 : 0 ≤ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))
        (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le))
    rw [show (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * 1 * ρ y - (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * 1 * ρ x =
        ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) * (ρ y - ρ x) by ring, abs_mul, abs_of_nonneg hker0]
    exact (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hy_dist hM₁0))
      hker0).trans_eq (by ring)
  have hmain := abs_integral_kernel_split_le hη_zero hΩ_open hx hε hr0 hr1 hdist hp_int hq_int
    hq_eq (mul_nonneg (hη_nonneg 0 le_rfl) hM₀0) hE_in
    (fun y hy ↦ by
      simpa only [one_mul, mul_one] using abs_kernel_mul_le hη_nonneg hη_anti
        (x := x) (y := y) (w := 1) hε zero_le_one (by norm_num) (hρ₀ y hy.1.1))
    (fun y _ ↦ by
      simpa only [one_mul, mul_one] using abs_kernel_mul_le hη_nonneg hη_anti
        (x := x) (y := y) (w := 1) hε zero_le_one (by norm_num) (hρ₀ x hx))
  simpa only [mul_one, mul_assoc] using hmain

/-- Existential uniform version of the local mass integral estimate. -/
theorem abs_integral_kernel_mul_rho_sub_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ_bd : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    ∃ C > 0, ∀ {ε r : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ r → r ≤ ε / 2 →
      ∀ x ∈ Ω, 2 * ε - r ≤ Metric.infDist x (frontier Ω) →
        |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ρ y) - etaMassConst (d := d) η * ρ x| ≤
          C * (ε + r / ε) := by
  let M' := max M 0; let C₁ := 2 * etaMassConst (d := d) η * M'
  let C₂ := 2 * η 0 * M' * (d : ℝ) * 2 ^ (d - 1) *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hC₁ : 0 ≤ C₁ := by have := etaMassConst_nonneg (d := d) hη_nonneg; positivity
  have hC₂ : 0 ≤ C₂ := by have := hη_nonneg 0 le_rfl; positivity
  obtain ⟨hρ₀, hρ₁⟩ := abs_rho_le_of_iterated_bound hρ_bd
  refine ⟨1 + C₁ + C₂, by linarith, fun {ε r} hε _ hr0 hr1 x hx hdist ↦ ?_⟩
  have hbound := abs_integral_kernel_mul_rho_sub_le_of_bounds hη_nonneg hη_anti hη_zero
    hΩ_open hρ_cd hρ₀ hρ₁ hε hr0 hr1 hx hdist
  have hrε : 0 ≤ r / ε := div_nonneg hr0 hε.le
  nlinarith

/-- Unperturbed ($r = 0$) local mass integral estimate. -/
theorem abs_integral_kernel_mul_rho_sub_le_of_infDist_ge {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ_bd : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ x ∈ Ω, 2 * ε ≤ Metric.infDist x (frontier Ω) →
        |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ρ y) - etaMassConst (d := d) η * ρ x| ≤
          C * ε := by
  obtain ⟨C, hC, h⟩ := abs_integral_kernel_mul_rho_sub_le hη_nonneg hη_anti hη_zero
    hΩ_open hρ_cd hρ_bd
  exact ⟨C, hC, fun {ε} hε hε1 x hx hdist ↦ by
    simpa using h hε hε1 le_rfl (by positivity) x hx (by simpa using hdist)⟩

/-- Local first-moment coordinate integral estimate (explicit bound):
$\left|\int_\Omega \varepsilon^{-d}\eta(\|x-y\|/\varepsilon)(y_k - x_k)\rho(y)\,dy -
\varepsilon^2\sigma_\eta \partial_k\rho(x)\right|
\le C\varepsilon^2(\varepsilon + r/\varepsilon^2)$.
-/
theorem abs_integral_kernel_mul_coord_mul_rho_sub_le_of_bounds {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ M₁ M₂ : ℝ} (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 2 ρ Ω)
    (hρ₀ : ∀ y ∈ Ω, |ρ y| ≤ M₀) (hρ₁ : ∀ y ∈ Ω, ‖fderiv ℝ ρ y‖ ≤ M₁)
    (hρ₂ : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ M₂)
    {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ ε / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hdist : 2 * ε - r ≤ Metric.infDist x (frontier Ω)) (k : Fin d) :
    |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y) -
        ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x| ≤
      4 * etaMassConst (d := d) η * M₂ * ε ^ 3 +
        4 * η 0 * (M₀ + M₁) * (d : ℝ) * 2 ^ d *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * r := by
  let B₁ := Metric.ball x (2 * ε - r); let B₂ := Metric.ball x (2 * ε)
  have hB₁_sub_Ω : B₁ ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx hdist
  have hB₁_sub_B₂ : B₁ ⊆ B₂ := Metric.ball_subset_ball (by linarith)
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hρ₀ x hx)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hρ₁ x hx)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hρ₂ x hx)
  have hlin_bd : ∀ y ∈ B₂, |ρ x + fderiv ℝ ρ x (y - x)| ≤ M₀ + 2 * M₁ * ε := fun y hy ↦ by
    have hy2 : ‖y - x‖ ≤ 2 * ε := (Metric.mem_ball.mp hy).le
    calc |ρ x + fderiv ℝ ρ x (y - x)| ≤ |ρ x| + |fderiv ℝ ρ x (y - x)| := abs_add_le _ _
      _ ≤ M₀ + ‖fderiv ℝ ρ x‖ * ‖y - x‖ := by
          gcongr
          · exact hρ₀ x hx
          · rw [← Real.norm_eq_abs]; exact (fderiv ℝ ρ x).le_opNorm _
      _ ≤ M₀ + M₁ * (2 * ε) := by gcongr; exact hρ₁ x hx
      _ = M₀ + 2 * M₁ * ε := by ring
  have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y k - x k :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const
  have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ρ x + fderiv ℝ ρ x (y - x) :=
    continuous_const.add ((fderiv ℝ ρ x).continuous.comp (continuous_id.sub continuous_const))
  have hp_int := integrableOn_kernel_mul hη_nonneg hη_anti x hε (by positivity)
    (hΩ_open.measurableSet.inter measurableSet_ball) Set.inter_subset_right
    (fun y ↦ y k - x k) hc1 ((hρ_cd.continuousOn.mono Set.inter_subset_left).aestronglyMeasurable
      (hΩ_open.measurableSet.inter measurableSet_ball))
    (fun y hy ↦ abs_coord_sub_le_of_mem_ball hy.2 k) (fun y hy ↦ hρ₀ y hy.1)
  have hq_int := integrableOn_kernel_mul hη_nonneg hη_anti x hε (by positivity)
    measurableSet_ball Subset.rfl (fun y ↦ y k - x k) hc1 hc2.measurable.aestronglyMeasurable
    (fun y hy ↦ abs_coord_sub_le_of_mem_ball hy k) hlin_bd
  have hq_eq : ∫ y in B₂,
        (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x)) =
      ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x := by
    have hres := setIntegral_ball_rescale x hε 2
      (fun y ↦ η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x)))
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦
        η (‖x - (x + ε • z)‖ / ε) * ((x + ε • z) k - x k) *
          (ρ x + fderiv ℝ ρ x ((x + ε • z) - x))) =
        fun z ↦ (ε * ρ x) * (η ‖z‖ * z k) +
          ∑ l : Fin d, (ε ^ 2 * partialDeriv l ρ x) * (η ‖z‖ * (z k * z l)) := by
      funext z
      have hfd : fderiv ℝ ρ x ((x + ε • z) - x) =
          ∑ l : Fin d, (ε * z l) * partialDeriv l ρ x := by
        rw [add_sub_cancel_left, fderiv_apply_eq_sum_partialDeriv]; simp
      rw [norm_sub_add_smul_div x z hε, show (x + ε • z) k - x k = ε * z k by simp,
        hfd, mul_add, Finset.mul_sum]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hrew : ∫ y in B₂,
          (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x)) =
        ∫ y in Metric.ball x (ε * 2),
          (ε ^ d)⁻¹ * (η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x))) := by
      dsimp only [B₂]; rw [mul_comm 2 ε]
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by ring
    rw [hrew, hres, hfun,
      integral_add ((integrableOn_eta_mul_coord_ball hη_nonneg hη_anti k).const_mul _)
        (integrable_finsetSum _ fun l _ ↦
          (integrableOn_eta_mul_coord_prod_ball hη_nonneg hη_anti k l).const_mul _),
      integral_const_mul, integral_eta_mul_coord_eq_zero, mul_zero, zero_add,
      integral_finsetSum _ fun l _ ↦
        (integrableOn_eta_mul_coord_prod_ball hη_nonneg hη_anti k l).const_mul _]
    have hsum_eq : ∑ l : Fin d, ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
          (ε ^ 2 * partialDeriv l ρ x) * (η ‖z‖ * (z k * z l)) =
        ∑ l : Fin d, if l = k then ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x
          else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [integral_const_mul]
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte, ← sq, integral_eta_mul_coord_sq]; ring
      · rw [ite_eq_right hlk, integral_eta_mul_coord_mul_coord_of_ne η (Ne.symm hlk), mul_zero]
    rw [hsum_eq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  have hE_in : |∫ y in B₁, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y -
      (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x)))| ≤
      4 * etaMassConst (d := d) η * M₂ * ε ^ 3 := by
    refine (abs_integral_kernel_sub_le_of_pointwise hη_nonneg hη_anti hε measurableSet_ball
      hB₁_sub_B₂ (hp_int.mono_set (Set.subset_inter hB₁_sub_Ω hB₁_sub_B₂))
      (hq_int.mono_set hB₁_sub_B₂) (K := 4 * M₂ * ε ^ 3) (by positivity) fun y hy ↦ ?_).trans_eq
      (by ring)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦
      hB₁_sub_Ω ((convex_ball x (2 * ε - r)).add_smul_sub_mem
        (Metric.mem_ball_self (by linarith)) hy ht)
    have htay : |ρ y - (ρ x + fderiv ℝ ρ x (y - x))| ≤ M₂ * ‖y - x‖ ^ 2 / 2 := by
      simpa using abs_sub_taylor_one_le hΩ_open hρ_cd hseg fun t ht ↦ hρ₂ _ (hseg t ht)
    have hy_dist : ‖y - x‖ ≤ 2 * ε := (Metric.mem_ball.mp (hB₁_sub_B₂ hy)).le
    have hy_coord := abs_coord_sub_le_of_mem_ball (hB₁_sub_B₂ hy) k
    have hker0 : 0 ≤ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))
        (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le))
    rw [show (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y -
        (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * (ρ x + fderiv ℝ ρ x (y - x)) =
        ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) * (y k - x k) *
          (ρ y - (ρ x + fderiv ℝ ρ x (y - x))) by ring,
      abs_mul, abs_mul, abs_of_nonneg hker0]
    have hrem : |ρ y - (ρ x + fderiv ℝ ρ x (y - x))| ≤ 2 * M₂ * ε ^ 2 :=
      htay.trans (by calc M₂ * ‖y - x‖ ^ 2 / 2 ≤ M₂ * (2 * ε) ^ 2 / 2 := by gcongr
        _ = 2 * M₂ * ε ^ 2 := by ring)
    calc ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) * |y k - x k| * |ρ y - (ρ x + fderiv ℝ ρ x (y - x))|
        ≤ ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) * (2 * ε) * (2 * M₂ * ε ^ 2) := by gcongr
      _ = 4 * M₂ * ε ^ 3 * ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) := by ring
  have hA0 : 0 ≤ η 0 * (2 * ε) * (M₀ + 2 * M₁) := by have := hη_nonneg 0 le_rfl; positivity
  have hmain := abs_integral_kernel_split_le hη_zero hΩ_open hx hε hr0 hr1 hdist hp_int hq_int
    hq_eq hA0 hE_in
    (fun y hy ↦ abs_kernel_mul_le hη_nonneg hη_anti hε (by positivity)
      (abs_coord_sub_le_of_mem_ball hy.1.2 k) ((hρ₀ y hy.1.1).trans (by linarith)))
    (fun y hy ↦ abs_kernel_mul_le hη_nonneg hη_anti hε (by positivity)
      (abs_coord_sub_le_of_mem_ball hy.1 k) ((hlin_bd y hy.1).trans (by nlinarith)))
  refine hmain.trans ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hη0 := hη_nonneg 0 le_rfl
    have hv0 : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) :=
      ENNReal.toReal_nonneg
    have h2d : (2 : ℝ) ^ m.succ = 2 * 2 ^ (m.succ - 1) := by rw [Nat.succ_sub_one, pow_succ']
    have heq1 : 2 * (η 0 * (2 * ε) * (M₀ + 2 * M₁)) * (m.succ : ℝ) * 2 ^ (m.succ - 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) * (r / ε) =
        2 * η 0 * (M₀ + 2 * M₁) * (m.succ : ℝ) * 2 ^ m.succ *
          (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) * r := by
      rw [h2d]; field_simp [hε.ne']
    have h2m : M₀ + 2 * M₁ ≤ 2 * (M₀ + M₁) := by linarith
    have hann_le : 2 * η 0 * (M₀ + 2 * M₁) * (m.succ : ℝ) * 2 ^ m.succ *
        (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) * r ≤
        4 * η 0 * (M₀ + M₁) * (m.succ : ℝ) * 2 ^ m.succ *
          (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) * r := by
      have : 0 ≤ 2 * η 0 * (m.succ : ℝ) * 2 ^ m.succ *
          (volume : Measure (EuclideanSpace ℝ (Fin m.succ))).real (Metric.ball 0 1) * r := by
        positivity
      nlinarith
    linarith

/-- Existential uniform version of the local first-moment coordinate integral estimate. -/
theorem abs_integral_kernel_mul_coord_mul_rho_sub_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 2 ρ Ω)
    (hρ_bd : ∀ k ≤ 2, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    ∃ C > 0, ∀ {ε r : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ r → r ≤ ε / 2 →
      ∀ x ∈ Ω, 2 * ε - r ≤ Metric.infDist x (frontier Ω) →
        ∀ k : Fin d,
          |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y) -
              ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x| ≤
            C * ε ^ 2 * (ε + r / ε ^ 2) := by
  let M' := max M 0; let C₁ := 4 * etaMassConst (d := d) η * M'
  let C₂ := 4 * η 0 * (M' + M') * (d : ℝ) * 2 ^ d *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hC₁ : 0 ≤ C₁ := by have := etaMassConst_nonneg (d := d) hη_nonneg; positivity
  have hC₂ : 0 ≤ C₂ := by have := hη_nonneg 0 le_rfl; positivity
  obtain ⟨hρ₀, hρ₁⟩ := abs_rho_le_of_iterated_bound (fun k hk ↦ hρ_bd k (by omega))
  have hρ₂ : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ M' := fun y hy ↦
    (hρ_bd 2 le_rfl y hy).trans (le_max_left M 0)
  refine ⟨1 + C₁ + C₂, by linarith, fun {ε r} hε hε1 hr0 hr1 x hx hdist k ↦ ?_⟩
  have hbound : |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y) -
      ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x| ≤ C₁ * ε ^ 3 + C₂ * r :=
    abs_integral_kernel_mul_coord_mul_rho_sub_le_of_bounds hη_nonneg hη_anti hη_zero
      hΩ_open hρ_cd hρ₀ hρ₁ hρ₂ hε hε1 hr0 hr1 hx hdist k
  have hsplit : C₁ * ε ^ 3 + C₂ * r = C₁ * ε ^ 2 * ε + C₂ * ε ^ 2 * (r / ε ^ 2) := by
    field_simp [pow_ne_zero 2 hε.ne']
  have hrε : 0 ≤ r / ε ^ 2 := div_nonneg hr0 (sq_nonneg ε); have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  nlinarith [mul_nonneg hC₁ hε2, mul_nonneg hC₂ hε2]

/-- Unperturbed ($r = 0$) local first-moment coordinate integral estimate. -/
theorem abs_integral_kernel_mul_coord_mul_rho_sub_le_of_infDist_ge {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 2 ρ Ω)
    (hρ_bd : ∀ k ≤ 2, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ x ∈ Ω, 2 * ε ≤ Metric.infDist x (frontier Ω) →
        ∀ k : Fin d,
          |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * ρ y) -
              ε ^ 2 * etaSecondMoment (d := d) η * partialDeriv k ρ x| ≤
            C * ε ^ 3 := by
  obtain ⟨C, hC, h⟩ := abs_integral_kernel_mul_coord_mul_rho_sub_le hη_nonneg hη_anti hη_zero
    hΩ_open hρ_cd hρ_bd
  exact ⟨C, hC, fun {ε} hε hε1 x hx hdist k ↦ by
    simpa [show C * ε ^ 2 * ε = C * ε ^ 3 by ring] using
      h hε hε1 le_rfl (by positivity) x hx (by simpa using hdist) k⟩

/-- Local second-moment coordinate integral estimate for $\mathrm{dist}(x, \partial\Omega) \ge
2\varepsilon$ (explicit bound). -/
theorem abs_integral_kernel_mul_coord_sq_mul_rho_sub_le_of_bounds {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ M₁ : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ₀ : ∀ y ∈ Ω, |ρ y| ≤ M₀) (hρ₁ : ∀ y ∈ Ω, ‖fderiv ℝ ρ y‖ ≤ M₁)
    {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hdist : 2 * ε ≤ Metric.infDist x (frontier Ω)) (k l : Fin d) :
    |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ y) -
        ε ^ 2 * (if k = l then etaSecondMoment (d := d) η * ρ x else 0)| ≤
      8 * etaMassConst (d := d) η * M₁ * ε ^ 3 := by
  let B₂ := Metric.ball x (2 * ε)
  have hB₂_sub : B₂ ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx hdist
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ y
  let P : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ x
  have hΩ_eq : ∫ y in Ω, F y = ∫ y in B₂, F y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ_open.measurableSet hB₂_sub fun y hy ↦ by
      simp [F, eta_dist_eq_zero_of_notMem_ball hη_zero hε hy.2]
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hρ₀ x hx)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hρ₁ x hx)
  have hc_prod : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ (y k - x k) * (y l - x l) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).sub continuous_const)
  have hprod_bd : ∀ y ∈ B₂, |(y k - x k) * (y l - x l)| ≤ 4 * ε ^ 2 := fun y hy ↦ by
    rw [abs_mul]; exact (mul_le_mul (abs_coord_sub_le_of_mem_ball hy k)
      (abs_coord_sub_le_of_mem_ball hy l) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hP_int : IntegrableOn P B₂ :=
    integrableOn_kernel_mul hη_nonneg hη_anti x hε (by positivity) measurableSet_ball Subset.rfl
      _ hc_prod aestronglyMeasurable_const hprod_bd (fun _ _ ↦ hρ₀ x hx)
  have hF_int : IntegrableOn F B₂ :=
    integrableOn_kernel_mul hη_nonneg hη_anti x hε (by positivity) measurableSet_ball Subset.rfl
      _ hc_prod ((hρ_cd.continuousOn.mono hB₂_sub).aestronglyMeasurable measurableSet_ball)
      hprod_bd (fun y hy ↦ hρ₀ y (hB₂_sub hy))
  have hP_eq : ∫ y in B₂, P y =
      ε ^ 2 * (if k = l then etaSecondMoment (d := d) η * ρ x else 0) := by
    have hres := setIntegral_ball_rescale x hε 2
      (fun y ↦ η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ x)
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦
        η (‖x - (x + ε • z)‖ / ε) * (((x + ε • z) k - x k) * ((x + ε • z) l - x l)) * ρ x) =
        fun z ↦ (ε ^ 2 * ρ x) * (η ‖z‖ * (z k * z l)) := funext fun z ↦ by
      rw [norm_sub_add_smul_div x z hε, show (x + ε • z) k - x k = ε * z k by simp,
        show (x + ε • z) l - x l = ε * z l by simp]; ring
    have hP_rew : ∫ y in B₂, P y = ∫ y in Metric.ball x (ε * 2),
        (ε ^ d)⁻¹ * (η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ x) := by
      dsimp only [P, B₂]; rw [mul_comm 2 ε]
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by ring
    rw [hP_rew, hres, hfun, integral_const_mul]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, ← sq, integral_eta_mul_coord_sq]; ring
    · rw [ite_eq_right hkl, integral_eta_mul_coord_mul_coord_of_ne η hkl, mul_zero, mul_zero]
  have hpt : ∀ y ∈ B₂,
      |F y - P y| ≤ 8 * M₁ * ε ^ 3 * ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) := fun y hy ↦ by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦
      hB₂_sub ((convex_ball x (2 * ε)).add_smul_sub_mem (Metric.mem_ball_self (by linarith)) hy ht)
    have hlip : |ρ y - ρ x| ≤ M₁ * ‖y - x‖ := by
      simpa using abs_sub_le_of_fderiv_bound hΩ_open hρ_cd hseg fun t ht ↦ hρ₁ _ (hseg t ht)
    have hy_dist : ‖y - x‖ ≤ 2 * ε := (Metric.mem_ball.mp hy).le
    have hyk := abs_coord_sub_le_of_mem_ball hy k; have hyl := abs_coord_sub_le_of_mem_ball hy l
    have hker0 : 0 ≤ (ε ^ d)⁻¹ * η (‖x - y‖ / ε) :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))
        (hη_nonneg _ (div_nonneg (norm_nonneg _) hε.le))
    rw [show F y - P y = ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) * ((y k - x k) * (y l - x l)) *
        (ρ y - ρ x) by dsimp only [F, P]; ring,
      abs_mul, abs_mul, abs_of_nonneg hker0, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hyk hyl (abs_nonneg _)
      (by positivity)) hker0) (hlip.trans (mul_le_mul_of_nonneg_left hy_dist hM₁0))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hΩ_eq, ← hP_eq, ← integral_sub hF_int hP_int]
  exact (abs_integral_kernel_sub_le_of_pointwise hη_nonneg hη_anti hε measurableSet_ball
    Subset.rfl hF_int hP_int (K := 8 * M₁ * ε ^ 3) (by positivity) hpt).trans_eq (by ring)

/-- Existential uniform version of the local second-moment coordinate integral estimate for
$\mathrm{dist}(x, \partial\Omega) \ge 2\varepsilon$. -/
theorem abs_integral_kernel_mul_coord_sq_mul_rho_sub_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ_bd : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ x ∈ Ω, 2 * ε ≤ Metric.infDist x (frontier Ω) →
        ∀ k l : Fin d,
          |(∫ y in Ω, (ε ^ d)⁻¹ * η (‖x - y‖ / ε) * ((y k - x k) * (y l - x l)) * ρ y) -
              ε ^ 2 * (if k = l then etaSecondMoment (d := d) η * ρ x else 0)| ≤
            C * ε ^ 3 := by
  let M' := max M 0; let C := 1 + 8 * etaMassConst (d := d) η * M'
  obtain ⟨hρ₀, hρ₁⟩ := abs_rho_le_of_iterated_bound hρ_bd
  have hC : 0 < C := by
    have := etaMassConst_nonneg (d := d) hη_nonneg; have := le_max_right M 0; positivity
  exact ⟨C, hC, fun {ε} hε _ x hx hdist k l ↦
    (abs_integral_kernel_mul_coord_sq_mul_rho_sub_le_of_bounds hη_nonneg hη_anti hη_zero
      hΩ_open hρ_cd hρ₀ hρ₁ hε hx hdist k l).trans (by gcongr; linarith)⟩

/-! ### Second-moment (variance) upper bounds on $\Omega$ -/

private lemma exists_integral_kernel_power_mul_rho_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ : ℝ}
    (hΩ_open : IsOpen Ω) (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y) (hρ_bd : ∀ y ∈ Ω, ρ y ≤ M₀)
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ) {ι : Type*}
    (w : EuclideanSpace ℝ (Fin d) → ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw_bd : ∀ {ε : ℝ}, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin d), ∀ i : ι,
      ∀ y ∈ Metric.ball x (2 * ε), (w x i y) ^ 2 ≤ c * ε ^ p) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin d), ∀ i : ι,
      ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w x i y) ^ 2 * ρ y ≤
        C * ε ^ ((p : ℤ) - d) := by
  let M' := max M₀ 0; let C := 1 + c * η 0 ^ 2 * M' *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 2)
  have hC : 0 < C := by have := hη_nonneg 0 le_rfl; have := le_max_right M₀ 0; positivity
  refine ⟨C, hC, fun {ε} hε x i ↦ ?_⟩
  let B₂ := Metric.ball x (2 * ε)
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w x i y) ^ 2 * ρ y
  have hΩ_eq : ∫ y in Ω, G y = ∫ y in Ω ∩ B₂, G y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ_open.measurableSet Set.inter_subset_left
      fun y hy ↦ by simp [G, eta_dist_eq_zero_of_notMem_ball hη_zero hε (fun h ↦ hy.2 ⟨hy.1, h⟩)]
  let C_pt := (ε ^ d)⁻¹ * ((ε ^ d)⁻¹ * (η 0 ^ 2 * (c * ε ^ p) * M'))
  have hG_bd : ∀ y ∈ Ω ∩ B₂, ‖G y‖ ≤ C_pt := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nonneg y hy.1))]
    have hη_le := eta_le_zero_of_antitoneOn hη_anti (div_nonneg (norm_nonneg (x - y)) hε.le)
    have hη0_le := hη_nonneg (‖x - y‖ / ε) (div_nonneg (norm_nonneg _) hε.le)
    have hw2 := hw_bd hε x i y hy.2; have hρy := (hρ_bd y hy.1).trans (le_max_left M₀ 0)
    have hρy0 := hρ_nonneg y hy.1; dsimp only [G, C_pt]
    rw [show ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * w x i y) ^ 2 =
      ((ε ^ d)⁻¹ * (ε ^ d)⁻¹) * (η (‖x - y‖ / ε) ^ 2 * (w x i y) ^ 2) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hη0_le hη_le 2)
      hw2 (sq_nonneg _) (sq_nonneg _)) (by positivity)) hρy hρy0 (by positivity)).trans_eq
      (by ring)
  have hvol_B₂ : (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ =
      ε ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 2) := by
    change (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball x (2 * ε)) = _
    rw [measureReal_def, measureReal_def, mul_comm 2 ε,
      Measure.addHaar_ball_mul_of_pos volume x hε 2, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le _)]
  have hvol_mono : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Ω ∩ B₂) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ :=
    measureReal_mono Set.inter_subset_right Metric.isBounded_ball.measure_lt_top.ne
  have hC_pt0 : 0 ≤ C_pt := by have := hη_nonneg 0 le_rfl; have := le_max_right M₀ 0; positivity
  have hpow : ε ^ ((p : ℤ) - d) = ε ^ p * (ε ^ d)⁻¹ := by
    rw [zpow_sub₀ hε.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [hΩ_eq, hpow]
  calc ∫ y in Ω ∩ B₂, G y ≤ ‖∫ y in Ω ∩ B₂, G y‖ := Real.le_norm_self _
    _ ≤ C_pt * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Ω ∩ B₂) :=
        norm_setIntegral_le_of_norm_le_const
          (Metric.isBounded_ball.subset Set.inter_subset_right).measure_lt_top hG_bd
    _ ≤ C_pt * (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ :=
        mul_le_mul_of_nonneg_left hvol_mono hC_pt0
    _ = (c * η 0 ^ 2 * M' * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 2)) *
          (ε ^ p * (ε ^ d)⁻¹) := by
        rw [hvol_B₂]; dsimp only [C_pt]; field_simp [pow_ne_zero d hε.ne']
    _ ≤ C * (ε ^ p * (ε ^ d)⁻¹) := by gcongr; linarith

/-- Second-moment upper bound on $\Omega$ for the kernel $y \mapsto \varepsilon^{-d}
\eta(\|x - y\|/\varepsilon)$. -/
theorem integral_kernel_sq_mul_rho_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ : ℝ}
    (hΩ_open : IsOpen Ω)
    (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y) (hρ_bd : ∀ y ∈ Ω, ρ y ≤ M₀) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε)) ^ 2 * ρ y ≤ C * ε ^ (-(d : ℤ)) := by
  obtain ⟨C, hC, h⟩ := exists_integral_kernel_power_mul_rho_le hη_nonneg hη_anti hη_zero
    hΩ_open hρ_nonneg hρ_bd 1 zero_le_one 0 (fun _ (_ : Unit) _ ↦ 1) (fun _ _ _ _ _ ↦ by norm_num)
  exact ⟨C, hC, fun {ε} hε x ↦ by simpa using h hε x ()⟩

/-- Second-moment upper bound on $\Omega$ for $y \mapsto \varepsilon^{-d}
\eta(\|x - y\|/\varepsilon)(y_k - x_k)$. -/
theorem integral_kernel_mul_coord_sq_mul_rho_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ : ℝ}
    (hΩ_open : IsOpen Ω)
    (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y) (hρ_bd : ∀ y ∈ Ω, ρ y ≤ M₀) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin d), ∀ k : Fin d,
      ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k)) ^ 2 * ρ y ≤
        C * ε ^ ((2 : ℤ) - d) :=
  exists_integral_kernel_power_mul_rho_le hη_nonneg hη_anti hη_zero hΩ_open hρ_nonneg hρ_bd
    4 (by norm_num) 2 (fun x k y ↦ y k - x k) fun {ε} hε x k y hy ↦ by
      have hyk := abs_coord_sub_le_of_mem_ball hy k
      nlinarith [sq_abs (y k - x k), abs_nonneg (y k - x k)]

/-- Second-moment upper bound on $\Omega$ for $y \mapsto \varepsilon^{-d}
\eta(\|x - y\|/\varepsilon)(y_k - x_k)(y_l - x_l)$. -/
theorem integral_kernel_mul_coord_mul_coord_sq_mul_rho_le {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ : ℝ}
    (hΩ_open : IsOpen Ω)
    (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y) (hρ_bd : ∀ y ∈ Ω, ρ y ≤ M₀) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin d), ∀ k l : Fin d,
      ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x - y‖ / ε) * (y k - x k) * (y l - x l)) ^ 2 * ρ y ≤
        C * ε ^ ((4 : ℤ) - d) := by
  obtain ⟨C, hC, h⟩ := exists_integral_kernel_power_mul_rho_le hη_nonneg hη_anti hη_zero
    hΩ_open hρ_nonneg hρ_bd 16 (by norm_num) 4 (fun x (p : Fin d × Fin d) y ↦
      (y p.1 - x p.1) * (y p.2 - x p.2)) fun {ε} hε x p y hy ↦ by
      have hy1 := abs_coord_sub_le_of_mem_ball hy p.1
      have hy2 := abs_coord_sub_le_of_mem_ball hy p.2
      have h1 : (y p.1 - x p.1) ^ 2 ≤ 4 * ε ^ 2 := by
        nlinarith [sq_abs (y p.1 - x p.1), abs_nonneg (y p.1 - x p.1)]
      have h2 : (y p.2 - x p.2) ^ 2 ≤ 4 * ε ^ 2 := by
        nlinarith [sq_abs (y p.2 - x p.2), abs_nonneg (y p.2 - x p.2)]
      rw [mul_pow]
      exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨C, hC, fun {ε} hε x k l ↦ by
    simpa only [mul_assoc, show ((4 : ℕ) : ℤ) = 4 from rfl] using h hε x (k, l)⟩

end Papers.arxiv_2104_10837
