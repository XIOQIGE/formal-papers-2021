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

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Continuum Laplacian Operator, C³ Norm, and Taylor Bounds

Self-contained Euclidean analysis on `EuclideanSpace ℝ (Fin d)` supporting the large-data
consistency of geometric graph Laplacians in Matthew Thorpe and Bao Wang, *Robust Certification
for Laplace Learning on Geometric Graphs* (arXiv:2104.10837v1, Appendix A).

## Main declarations

* Kernel moments and symmetries: `Papers.arxiv_2104_10837.etaMassConst`,
  `Papers.arxiv_2104_10837.etaSecondMoment`, `etaMassConst_pos`, `etaSecondMoment_pos`,
  `integral_eta_mul_coord_eq_zero`, `integral_eta_mul_coord_mul_coord_of_ne`,
  `integral_eta_mul_coord_sq`.
* Differential operators and $C^3(\overline{\Omega})$ norm:
  `Papers.arxiv_2104_10837.partialDeriv`, `Papers.arxiv_2104_10837.continuumLaplacian`,
  `continuumLaplacian_eq_sum`, `Papers.arxiv_2104_10837.IsC3OnClosure`,
  `Papers.arxiv_2104_10837.c3Norm`, `norm_iteratedFDeriv_le_c3Norm`,
  `abs_continuumLaplacian_le`.
* Multivariate directional Taylor remainder estimates (`abs_sub_le_of_fderiv_bound`,
  `abs_sub_taylor_one_le`, `abs_sub_taylor_two_le`, `abs_sub_taylor_two_le_c3Norm`).

## Source correspondence

* Appendix A: definitions of $C_\eta$, $\sigma_\eta$, $\mathcal{L}\varphi$,
  $\|\varphi\|_{C^3(\overline{\Omega})}$, and multivariate directional Taylor remainder estimates
  under assumptions (A1), (A2), and (A4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory Metric Set
open scoped ContDiff Pointwise

/-! ### Kernel moments and radial symmetries -/

/-- Total mass constant $C_\eta = \int_{B(0,2)} \eta(\|z\|)\,dz$ of a radial kernel `η`. -/
def etaMassConst {d : ℕ} (η : ℝ → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖

theorem etaMassConst_def {d : ℕ} (η : ℝ → ℝ) :
    etaMassConst (d := d) η =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ := rfl

/-- Second-moment constant $\sigma_\eta = \int_{B(0,2)} \eta(\|z\|) |z_0|^2\,dz$ of `η`. -/
def etaSecondMoment {d : ℕ} (η : ℝ → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
    η ‖z‖ * (if h : 0 < d then z ⟨0, h⟩ else 0) ^ 2

theorem etaSecondMoment_def {d : ℕ} (η : ℝ → ℝ) :
    etaSecondMoment (d := d) η =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
        η ‖z‖ * (if h : 0 < d then z ⟨0, h⟩ else 0) ^ 2 := rfl

theorem etaSecondMoment_eq_of_pos {d : ℕ} (hd : 0 < d) (η : ℝ → ℝ) :
    etaSecondMoment (d := d) η =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ * (z ⟨0, hd⟩) ^ 2 := by
  simp [etaSecondMoment_def, dite_eq_left hd]

private lemma eta_le_zero_of_antitoneOn {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : η t ≤ η 0 :=
  hη_anti (by simp) ht ht

private lemma antitone_eta_ext {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Set.Ici 0)) :
    Antitone (fun t : ℝ ↦ if 0 ≤ t then η t else η 0) := by
  intro s t hst
  dsimp only
  split_ifs with ht hs hs
  · exact hη_anti hs ht hst
  · exact hη_anti (by simp) ht ht
  · exact absurd (hs.trans hst) ht
  · exact le_rfl

lemma measurable_eta_norm {d : ℕ} {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Set.Ici 0)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖) := by
  let η' : ℝ → ℝ := fun t ↦ if 0 ≤ t then η t else η 0
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖) = fun z ↦ η' ‖z‖ :=
    funext fun z ↦ (ite_eq_left (norm_nonneg z)).symm
  rw [heq]; exact (antitone_eta_ext hη_anti).measurable.comp continuous_norm.measurable

lemma measurable_eta_dist {d : ℕ} {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Set.Ici 0))
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ η (‖x - y‖ / ε)) := by
  let η' : ℝ → ℝ := fun t ↦ if 0 ≤ t then η t else η 0
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ η (‖x - y‖ / ε)) =
      fun y ↦ η' (‖x - y‖ / ε) :=
    funext fun y ↦ (ite_eq_left (div_nonneg (norm_nonneg _) hε)).symm
  rw [heq]
  exact (antitone_eta_ext hη_anti).measurable.comp
    ((continuous_const.sub continuous_id).norm.div_const ε).measurable

lemma eta_dist_eq_zero_of_notMem_ball {d : ℕ} {η : ℝ → ℝ}
    (hη_zero : ∀ t, 2 ≤ t → η t = 0) {x y : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hy : y ∉ Metric.ball x (2 * ε)) :
    η (‖x - y‖ / ε) = 0 := by
  apply hη_zero; rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
  exact (le_div_iff₀ hε).mpr hy

private lemma integrableOn_of_aestronglyMeasurable_of_bound {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_bdd : Bornology.IsBounded s) (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    {C : ℝ} (hf_bd : ∀ y ∈ s, |f y| ≤ C) (hs_meas : MeasurableSet s) :
    IntegrableOn f s := by
  have : Fact (volume s < ⊤) := ⟨hs_bdd.measure_lt_top⟩
  refine ⟨hf_meas, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [ae_restrict_mem hs_meas] with y hy
  simpa [Real.norm_eq_abs] using hf_bd y hy

lemma integrableOn_eta_norm_ball {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0)) (r : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖) (Metric.ball 0 r) := by
  refine integrableOn_of_aestronglyMeasurable_of_bound Metric.isBounded_ball
    (measurable_eta_norm hη_anti).aestronglyMeasurable (C := η 0) (fun z _ ↦ ?_)
    measurableSet_ball
  rw [abs_of_nonneg (hη_nonneg _ (norm_nonneg z))]
  exact eta_le_zero_of_antitoneOn hη_anti (norm_nonneg z)

/-- The kernel mass constant $C_\eta$ is nonnegative under (A4). -/
theorem etaMassConst_nonneg {d : ℕ} {η : ℝ → ℝ} (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) :
    0 ≤ etaMassConst (d := d) η := by
  rw [etaMassConst_def]
  exact setIntegral_nonneg measurableSet_ball fun z _ ↦ hη_nonneg ‖z‖ (norm_nonneg z)

/-- The kernel mass constant $C_\eta$ is strictly positive under (A4). -/
theorem etaMassConst_pos {d : ℕ} {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_ge_one : ∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ η t) :
    0 < etaMassConst (d := d) η := by
  have hint_two := integrableOn_eta_norm_ball (d := d) hη_nonneg hη_anti 2
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (Metric.ball 0 1) :=
    integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hle_set : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ≤
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, η ‖z‖ :=
    setIntegral_mono_on hint_one (hint_two.mono_set hsub) measurableSet_ball fun z hz ↦
      hη_ge_one ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  have hle_two : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, η ‖z‖ ≤
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ :=
    setIntegral_mono_set hint_two (Eventually.of_forall fun z ↦ hη_nonneg ‖z‖ (norm_nonneg z))
      (Eventually.of_forall fun _ h ↦ hsub h)
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have h1 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by simp [smul_eq_mul]
  rw [etaMassConst_def]; linarith

/-- The kernel second-moment constant $\sigma_\eta$ is nonnegative under (A4). -/
theorem etaSecondMoment_nonneg {d : ℕ} {η : ℝ → ℝ} (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) :
    0 ≤ etaSecondMoment (d := d) η := by
  rw [etaSecondMoment_def]
  exact setIntegral_nonneg measurableSet_ball fun z _ ↦
    mul_nonneg (hη_nonneg ‖z‖ (norm_nonneg z)) (sq_nonneg _)

/-- When $d > 0$, the kernel second-moment constant $\sigma_\eta$ is strictly positive under
(A4). -/
theorem etaSecondMoment_pos {d : ℕ} (hd : 0 < d) {η : ℝ → ℝ}
    (hη_nonneg : ∀ t ≥ 0, 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 0))
    (hη_ge_one : ∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ η t) :
    0 < etaSecondMoment (d := d) η := by
  rw [etaSecondMoment_eq_of_pos hd]
  let idx : Fin d := ⟨0, hd⟩
  let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx (1 / 2 : ℝ)
  let B' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c (1 / 4 : ℝ)
  have hc_norm : ‖c‖ = (1 / 2 : ℝ) := by simp [c, PiLp.norm_single]
  have hB'_sub : B' ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
    linarith
  have hB'_val : ∀ z ∈ B', (1 / 16 : ℝ) ≤ η ‖z‖ * (z idx) ^ 2 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
    have hη_ge := hη_ge_one ‖z‖ (norm_nonneg z) (by linarith)
    have hcoord : |z idx - 1 / 2| < 1 / 4 := by
      rw [← show (z - c) idx = z idx - 1 / 2 by simp [c]]
      exact (PiLp.norm_apply_le (z - c) idx).trans_lt hz
    have hz_idx : 1 / 4 ≤ z idx := by linarith [(abs_lt.mp hcoord).1]
    nlinarith
  have hint_two : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖z‖ * (z idx) ^ 2)
      (Metric.ball 0 2) := by
    refine integrableOn_of_aestronglyMeasurable_of_bound Metric.isBounded_ball
      ((measurable_eta_norm hη_anti).aestronglyMeasurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) idx).pow 2).aestronglyMeasurable)
      (C := η 0 * 4) (fun z hz ↦ ?_) measurableSet_ball
    rw [abs_of_nonneg (mul_nonneg (hη_nonneg _ (norm_nonneg z)) (sq_nonneg _))]
    have h2 : |z idx| ≤ 2 := (PiLp.norm_apply_le z idx).trans (mem_ball_zero_iff.mp hz).le
    exact mul_le_mul (eta_le_zero_of_antitoneOn hη_anti (norm_nonneg z))
      (by nlinarith [abs_nonneg (z idx), sq_abs (z idx)]) (sq_nonneg _) (hη_nonneg 0 le_rfl)
  have hint_B' : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 16 : ℝ)) B' :=
    integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
  have hle1 := setIntegral_mono_on hint_B' (hint_two.mono_set hB'_sub) measurableSet_ball hB'_val
  have hle2 := setIntegral_mono_set hint_two
    (Eventually.of_forall fun z ↦ mul_nonneg (hη_nonneg _ (norm_nonneg z)) (sq_nonneg _))
    (Eventually.of_forall fun _ h ↦ hB'_sub h)
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real B' :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by norm_num)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hconst_int : ∫ z in B', (1 / 16 : ℝ) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real B' * (1 / 16) := by simp [smul_eq_mul]
  linarith

private noncomputable def coordReflect {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 fun k ↦ if k = i then -z k else z k
  map_add' z w := by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c z := by
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  invFun z := WithLp.toLp 2 fun k ↦ if k = i then -z k else z k
  left_inv z := by ext k; dsimp; split_ifs <;> ring
  right_inv z := by ext k; dsimp; split_ifs <;> ring
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖if k = i then -z k else z k‖ ^ 2 = ‖z k‖ ^ 2
    split_ifs <;> simp

private lemma coordReflect_apply {d : ℕ} (i k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordReflect i z k = if k = i then -z k else z k := rfl

private lemma setIntegral_ball_comp_lie {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, g (T z) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, g z := by
  have hpre : T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r = Metric.ball 0 r := by
    ext z; simp [Metric.mem_ball, dist_zero_right]
  have hmp := T.measurePreserving.setIntegral_preimage_emb T.toMeasurableEquiv.measurableEmbedding
    g (Metric.ball 0 r)
  simpa [hpre] using hmp

/-- First-moment coordinate integral of a radial kernel on $B(0, 2)$ vanishes by negation
symmetry. -/
theorem integral_eta_mul_coord_eq_zero {d : ℕ} (η : ℝ → ℝ) (i : Fin d) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ * z i = 0 := by
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have hcomp := setIntegral_ball_comp_lie T (fun z ↦ η ‖z‖ * z i) 2
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖T z‖ * (T z) i) =
      fun z ↦ -(η ‖z‖ * z i) := by
    funext z; change η ‖-z‖ * (-z i) = -(η ‖z‖ * z i); rw [norm_neg, mul_neg]
  rw [hfun, integral_neg] at hcomp; linarith

/-- Off-diagonal second-moment coordinate integral on $B(0, 2)$ vanishes by coordinate
reflection. -/
theorem integral_eta_mul_coord_mul_coord_of_ne {d : ℕ} (η : ℝ → ℝ) {i j : Fin d}
    (hij : i ≠ j) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ * (z i * z j) = 0 := by
  have hcomp := setIntegral_ball_comp_lie (coordReflect i) (fun z ↦ η ‖z‖ * (z i * z j)) 2
  have hrefl : (fun z : EuclideanSpace ℝ (Fin d) ↦
      η ‖coordReflect i z‖ * (coordReflect i z i * coordReflect i z j)) =
      fun z ↦ -(η ‖z‖ * (z i * z j)) := by
    funext z
    rw [(coordReflect i).norm_map, coordReflect_apply, coordReflect_apply,
      ite_eq_left rfl, ite_eq_right hij.symm]
    ring
  rw [hrefl, integral_neg] at hcomp; linarith

/-- Diagonal second-moment coordinate integral on $B(0, 2)$ equals $\sigma_\eta$ by
coordinate swap. -/
theorem integral_eta_mul_coord_sq {d : ℕ} (η : ℝ → ℝ) (i : Fin d) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, η ‖z‖ * (z i) ^ 2 =
      etaSecondMoment (d := d) η := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [etaSecondMoment_eq_of_pos hd]
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd⟩ i
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hcomp := setIntegral_ball_comp_lie T (fun z ↦ η ‖z‖ * (z ⟨0, hd⟩) ^ 2) 2
  have hswap : (fun z : EuclideanSpace ℝ (Fin d) ↦ η ‖T z‖ * (T z ⟨0, hd⟩) ^ 2) =
      fun z ↦ η ‖z‖ * (z i) ^ 2 := by
    funext z; rw [T.norm_map]
    simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, σ]
  rwa [hswap] at hcomp

/-! ### Continuum weighted Laplacian and $C^3(\overline{\Omega})$ norm -/

/-- Directional partial derivative $\partial_k f(x) = Df(x)(e_k)$ on `EuclideanSpace ℝ (Fin d)`.
-/
def partialDeriv {d : ℕ} (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

theorem partialDeriv_def {d : ℕ} (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv k f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

theorem partialDeriv_apply {d : ℕ} (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

@[simp]
theorem partialDeriv_const {d : ℕ} (k : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (fun _ ↦ c) x = 0 := by simp [partialDeriv_apply]

theorem partialDeriv_add {d : ℕ} (k : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y ↦ f y + g y) x = partialDeriv k f x + partialDeriv k g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

theorem partialDeriv_const_mul {d : ℕ} (k : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun y ↦ c * f y) x = c * partialDeriv k f x := by
  simp [partialDeriv_apply, fderiv_const_mul hf]

theorem partialDeriv_mul {d : ℕ} (k : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y ↦ f y * g y) x =
      partialDeriv k f x * g x + f x * partialDeriv k g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem partialDeriv_sq {d : ℕ} (k : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv k f x := by
  have h : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
  rw [h, partialDeriv_mul k hf hf]; ring

theorem abs_partialDeriv_le_norm_fderiv {d : ℕ} (k : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv k f x| ≤ ‖fderiv ℝ f x‖ := by
  rw [partialDeriv_apply, ← Real.norm_eq_abs]
  exact ((fderiv ℝ f x).le_opNorm _).trans_eq (by simp [PiLp.norm_single])

theorem partialDeriv_partialDeriv_eq_iteratedFDeriv {d : ℕ} (k l : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv k (partialDeriv l f) x =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))
  have hclm : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) x =
      ev.comp (fderiv ℝ (fderiv ℝ f) x) := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [partialDeriv_apply, partialDeriv_def, hclm, ContinuousLinearMap.comp_apply,
    iteratedFDeriv_two_apply]; rfl

theorem abs_partialDeriv_partialDeriv_le_norm_iteratedFDeriv {d : ℕ} (k l : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    |partialDeriv k (partialDeriv l f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [partialDeriv_partialDeriv_eq_iteratedFDeriv k l hf, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans_eq
    (by simp [Fin.prod_univ_two, PiLp.norm_single])

theorem fderiv_apply_eq_sum_partialDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f x h = ∑ k : Fin d, h k * partialDeriv k f x := by
  conv_lhs =>
    rw [show h = ∑ k : Fin d, h k • EuclideanSpace.single k (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, partialDeriv_apply]

theorem iteratedFDeriv_two_apply_eq_sum_partialDeriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (h : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 f x (fun _ ↦ h) =
      ∑ k : Fin d, ∑ l : Fin d, h k * h l * partialDeriv k (partialDeriv l f) x := by
  have hh : h = ∑ k : Fin d, h k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [show (fun _ : Fin 2 ↦ h) = fun _ : Fin 2 ↦
      ∑ k ∈ (Finset.univ : Finset (Fin d)), h k • EuclideanSpace.single k (1 : ℝ) from
    funext fun _ ↦ hh]
  change (iteratedFDeriv ℝ 2 f x).toMultilinearMap _ = _
  rw [(iteratedFDeriv ℝ 2 f x).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  have heq : ∑ r : Fin 2 → Fin d,
      (iteratedFDeriv ℝ 2 f x).toMultilinearMap (fun i ↦ h (r i) • EuclideanSpace.single (r i) 1) =
      ∑ r : Fin 2 → Fin d,
        h (r 0) * h (r 1) * partialDeriv (r 0) (partialDeriv (r 1) f) x :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [(iteratedFDeriv ℝ 2 f x).toMultilinearMap.map_smul_univ, smul_eq_mul]
      have hvec : (fun i : Fin 2 ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
          ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1] := by
        ext i j; fin_cases i <;> rfl
      change (∏ i : Fin 2, h (r i)) *
          iteratedFDeriv ℝ 2 f x (fun i ↦ EuclideanSpace.single (r i) 1) = _
      rw [Fin.prod_univ_two, hvec, ← partialDeriv_partialDeriv_eq_iteratedFDeriv (r 0) (r 1) hf,
        mul_comm]
  rw [heq]
  let e : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun r ↦ (r 0, r 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun r ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by simp [e]

/-- Continuum weighted Laplacian
$\mathcal{L}\varphi(x) = \frac{\sigma_\eta}{\rho(x)}\,\mathrm{div}(\rho^2\nabla\varphi)(x)$. -/
def continuumLaplacian {d : ℕ} (η : ℝ → ℝ) (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (etaSecondMoment (d := d) η / ρ x) *
    ∑ k : Fin d, partialDeriv k (fun y ↦ ρ y ^ 2 * partialDeriv k φ y) x

theorem continuumLaplacian_def {d : ℕ} (η : ℝ → ℝ) (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumLaplacian η ρ φ = fun x ↦
      (etaSecondMoment (d := d) η / ρ x) *
        ∑ k : Fin d, partialDeriv k (fun y ↦ ρ y ^ 2 * partialDeriv k φ y) x := rfl

theorem continuumLaplacian_apply {d : ℕ} (η : ℝ → ℝ) (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuumLaplacian η ρ φ x =
      (etaSecondMoment (d := d) η / ρ x) *
        ∑ k : Fin d, partialDeriv k (fun y ↦ ρ y ^ 2 * partialDeriv k φ y) x := rfl

/-- Expanded formula for the continuum weighted Laplacian at a point where $\rho(x) \ne 0$,
$\rho$ is $C^1$ near $x$, and $\varphi$ is $C^2$ near $x$. -/
theorem continuumLaplacian_eq_sum {d : ℕ} (η : ℝ → ℝ) {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρx : ρ x ≠ 0) (hρ : ContDiffAt ℝ 1 ρ x)
    (hφ : ContDiffAt ℝ 2 φ x) :
    continuumLaplacian η ρ φ x =
      etaSecondMoment (d := d) η *
        ∑ k : Fin d, (2 * partialDeriv k ρ x * partialDeriv k φ x +
          ρ x * partialDeriv k (partialDeriv k φ) x) := by
  have hρ_diff := hρ.differentiableAt one_ne_zero
  have hρsq_diff : DifferentiableAt ℝ (fun y ↦ ρ y ^ 2) x := hρ_diff.pow 2
  have hfderiv_φ_diff := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsum : ∑ k : Fin d, partialDeriv k (fun y ↦ ρ y ^ 2 * partialDeriv k φ y) x =
      ρ x * ∑ k : Fin d, (2 * partialDeriv k ρ x * partialDeriv k φ x +
        ρ x * partialDeriv k (partialDeriv k φ) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
    have hpk_diff : DifferentiableAt ℝ (partialDeriv k φ) x :=
      ev.differentiableAt.comp x hfderiv_φ_diff
    rw [partialDeriv_mul k hρsq_diff hpk_diff, partialDeriv_sq k hρ_diff]; ring
  rw [continuumLaplacian_apply, hsum]; field_simp [hρx]

/-- Predicate that `φ` is $C^3$ on an open neighborhood of $\overline{\Omega}$. -/
def IsC3OnClosure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 3 φ U

theorem isC3OnClosure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC3OnClosure Ω φ ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 3 φ U :=
  Iff.rfl

@[simp, grind =]
theorem isC3OnClosure_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC3OnClosure Ω φ ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 3 φ U :=
  Iff.rfl

theorem IsC3OnClosure.contDiffAt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsC3OnClosure Ω φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) : ContDiffAt ℝ 3 φ x := by
  obtain ⟨U, hU_open, hKU, hφU⟩ := hφ; exact hφU.contDiffAt (hU_open.mem_nhds (hKU hx))

/-- $C^3(\overline{\Omega})$ norm defined as the sum over $0 \le k \le 3$ of the supremum of
$\|D^k\varphi(x)\|$ over $x \in \overline{\Omega}$. -/
def c3Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4, sSup ((fun x ↦ ‖iteratedFDeriv ℝ k φ x‖) '' closure Ω)

theorem c3Norm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    c3Norm Ω φ =
      ∑ k ∈ Finset.range 4, sSup ((fun x ↦ ‖iteratedFDeriv ℝ k φ x‖) '' closure Ω) := rfl

theorem c3Norm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ c3Norm Ω φ := by
  rw [c3Norm_def]
  exact Finset.sum_nonneg fun k _ ↦ Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

theorem norm_iteratedFDeriv_le_c3Norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ : IsC3OnClosure Ω φ) {k : ℕ} (hk : k ≤ 3) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) : ‖iteratedFDeriv ℝ k φ x‖ ≤ c3Norm Ω φ := by
  obtain ⟨U, hU_open, hKU, hφU⟩ := hφ
  obtain ⟨A, -, hA⟩ := hφU.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU_open
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure) hKU
  have hbdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' closure Ω) :=
    ⟨A, by rintro _ ⟨y, hy, rfl⟩; exact hA k hk y hy⟩
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans (by
    rw [c3Norm_def]
    exact Finset.single_le_sum (f := fun j ↦ sSup ((fun y ↦ ‖iteratedFDeriv ℝ j φ y‖) ''
      closure Ω)) (fun j _ ↦ Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _))
      (Finset.mem_range.mpr (by omega)))

theorem abs_le_c3Norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ : IsC3OnClosure Ω φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    |φ x| ≤ c3Norm Ω φ := by
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    norm_iteratedFDeriv_le_c3Norm hΩ_bdd hφ (k := 0) (by omega) hx

theorem norm_fderiv_le_c3Norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ : IsC3OnClosure Ω φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    ‖fderiv ℝ φ x‖ ≤ c3Norm Ω φ := by
  simpa [norm_iteratedFDeriv_one] using
    norm_iteratedFDeriv_le_c3Norm hΩ_bdd hφ (k := 1) (by omega) hx

theorem abs_partialDeriv_le_c3Norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ : IsC3OnClosure Ω φ) (k : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) : |partialDeriv k φ x| ≤ c3Norm Ω φ :=
  (abs_partialDeriv_le_norm_fderiv k φ x).trans (norm_fderiv_le_c3Norm hΩ_bdd hφ hx)

theorem abs_partialDeriv_partialDeriv_le_c3Norm {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hφ : IsC3OnClosure Ω φ) (k l : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    |partialDeriv k (partialDeriv l φ) x| ≤ c3Norm Ω φ :=
  (abs_partialDeriv_partialDeriv_le_norm_iteratedFDeriv k l
    ((hφ.contDiffAt hx).of_le (by norm_num))).trans
    (norm_iteratedFDeriv_le_c3Norm hΩ_bdd hφ (k := 2) (by omega) hx)

theorem c3Norm_le_of_forall_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ k < 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    c3Norm Ω φ ≤ 4 * M := by
  rw [c3Norm_def]
  calc ∑ k ∈ Finset.range 4, sSup ((fun x ↦ ‖iteratedFDeriv ℝ k φ x‖) '' closure Ω)
      ≤ ∑ _k ∈ Finset.range 4, M := Finset.sum_le_sum fun k hk ↦ by
        rcases Set.eq_empty_or_nonempty (closure Ω) with hemp | hne
        · simpa [hemp] using hM0
        · exact csSup_le (hne.image _) (by
            rintro _ ⟨x, hx, rfl⟩; exact hM k (Finset.mem_range.mp hk) x hx)
    _ = 4 * M := by simp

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

/-- Uniform bound $|\mathcal{L}\varphi(x)| \le C \|\varphi\|_{C^3(\overline{\Omega})}$ for $x \in
\Omega$, with explicit constant depending on $d$, $\eta$, and the $C^1(\Omega)$ bound on $\rho$. -/
theorem abs_continuumLaplacian_le_of_bounds {d : ℕ} (η : ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ M₁ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ₀ : ∀ x ∈ Ω, |ρ x| ≤ M₀) (hρ₁ : ∀ x ∈ Ω, ‖fderiv ℝ ρ x‖ ≤ M₁)
    (hφ : IsC3OnClosure Ω φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    |continuumLaplacian η ρ φ x| ≤
      |etaSecondMoment (d := d) η| * (d : ℝ) * (2 * M₁ + M₀) * c3Norm Ω φ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hρ₀ x hx)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hρ₁ x hx)
  have hc3 := c3Norm_nonneg Ω φ
  by_cases hρx : ρ x = 0
  · simp only [continuumLaplacian_apply, hρx, div_zero, zero_mul, abs_zero]; positivity
  · rw [continuumLaplacian_eq_sum η hρx (hρ_cd.contDiffAt (hΩ_open.mem_nhds hx))
      ((hφ.contDiffAt (subset_closure hx)).of_le (by norm_num)), abs_mul]
    have hterm : ∀ k : Fin d, |2 * partialDeriv k ρ x * partialDeriv k φ x +
          ρ x * partialDeriv k (partialDeriv k φ) x| ≤ (2 * M₁ + M₀) * c3Norm Ω φ := fun k ↦ by
      have hpρ := (abs_partialDeriv_le_norm_fderiv k ρ x).trans (hρ₁ x hx)
      have hpφ := abs_partialDeriv_le_c3Norm hΩ_bdd hφ k (subset_closure hx)
      have hppφ := abs_partialDeriv_partialDeriv_le_c3Norm hΩ_bdd hφ k k (subset_closure hx)
      have htri : |2 * partialDeriv k ρ x * partialDeriv k φ x +
          ρ x * partialDeriv k (partialDeriv k φ) x| ≤
          2 * |partialDeriv k ρ x| * |partialDeriv k φ x| +
          |ρ x| * |partialDeriv k (partialDeriv k φ) x| :=
        (abs_add_le _ _).trans (by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; rfl)
      have hbd : 2 * |partialDeriv k ρ x| * |partialDeriv k φ x| +
          |ρ x| * |partialDeriv k (partialDeriv k φ) x| ≤
          2 * M₁ * c3Norm Ω φ + M₀ * c3Norm Ω φ := by gcongr; exact hρ₀ x hx
      linarith
    have hsum : |∑ k : Fin d, (2 * partialDeriv k ρ x * partialDeriv k φ x +
          ρ x * partialDeriv k (partialDeriv k φ) x)| ≤
        (d : ℝ) * ((2 * M₁ + M₀) * c3Norm Ω φ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)

/-- Existential form of the uniform continuum Laplacian bound
$|\mathcal{L}\varphi(x)| \le C \|\varphi\|_{C^3(\overline{\Omega})}$ for all
$\varphi \in C^3(\overline{\Omega})$ and $x \in \Omega$. -/
theorem abs_continuumLaplacian_le {d : ℕ} (η : ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hρ_cd : ContDiffOn ℝ 1 ρ Ω)
    (hρ_bd : ∀ k ≤ 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k ρ x‖ ≤ M) :
    ∃ C > 0, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
      ∀ x ∈ Ω, |continuumLaplacian η ρ φ x| ≤ C * c3Norm Ω φ := by
  let M' := max M 0; obtain ⟨hρ₀, hρ₁⟩ := abs_rho_le_of_iterated_bound hρ_bd
  refine ⟨1 + |etaSecondMoment (d := d) η| * (d : ℝ) * (3 * M'), by positivity,
    fun φ hφ x hx ↦ ?_⟩
  have hle := abs_continuumLaplacian_le_of_bounds η hΩ_open hΩ_bdd hρ_cd hρ₀ hρ₁ hφ hx
  have hc3 := c3Norm_nonneg Ω φ
  nlinarith [abs_nonneg (etaSecondMoment (d := d) η)]

/-! ### Multivariate directional Taylor remainder bounds -/

/-- The `m`-th ordinary derivative of the restriction `s ↦ f (x + s • h)` agrees with
`iteratedFDeriv ℝ m f (x + t • h) (fun _ ↦ h)` whenever `f` is `C^m` at `x + t • h`. -/
theorem iteratedDeriv_comp_add_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x h : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    ∀ {m : ℕ}, ContDiffAt ℝ m f (x + t • h) →
      iteratedDeriv m (fun s : ℝ ↦ f (x + s • h)) t =
        iteratedFDeriv ℝ m f (x + t • h) (fun _ ↦ h)
  | 0, _ => by simp [iteratedFDeriv_zero_apply]
  | m + 1, hf => by
    have hev_cd : ∀ᶠ y in nhds (x + t • h), ContDiffAt ℝ (m + 1) f y :=
      hf.eventually (by simp)
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • h) t := by fun_prop
    have hev : (fun s : ℝ ↦ iteratedDeriv m (fun u : ℝ ↦ f (x + u • h)) s) =ᶠ[nhds t]
        fun s ↦ iteratedFDeriv ℝ m f (x + s • h) (fun _ ↦ h) := by
      filter_upwards [hcont.tendsto.eventually hev_cd] with s hs
      exact iteratedDeriv_comp_add_smul (hs.of_le (by exact_mod_cast Nat.le_succ m))
    rw [iteratedDeriv_succ, hev.deriv_eq, hf.deriv_fderiv_add_smul]

private lemma contDiffAt_comp_add_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    {x h : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : x + t • h ∈ U) :
    ContDiffAt ℝ n (fun s : ℝ ↦ f (x + s • h)) t :=
  (hf.contDiffAt (hU.mem_nhds ht)).comp t
    (((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt).of_le le_top)

private lemma abs_sub_taylorWithinEval_add_smul_le {d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1) f U)
    {x h : EuclideanSpace ℝ (Fin d)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • h)‖ ≤ M) :
    |f (x + h) - taylorWithinEval (fun s : ℝ ↦ f (x + s • h)) n Set.univ 0 1| ≤
      M * ‖h‖ ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • h)
  have hg_cd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) g t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact contDiffAt_comp_add_smul hU hf (hseg t ht)
  have hg_bd : ∀ t ∈ Set.uIoo (0 : ℝ) 1,
      |iteratedDeriv (n + 1) g t| ≤ M * ‖h‖ ^ (n + 1) := fun t ht ↦ by
    rw [Set.uIoo_of_le zero_le_one] at ht
    have ht' := Set.Ioo_subset_Icc_self ht
    have hcd : ContDiffAt ℝ (n + 1) f (x + t • h) := hf.contDiffAt (hU.mem_nhds (hseg t ht'))
    change |iteratedDeriv (n + 1) (fun s : ℝ ↦ f (x + s • h)) t| ≤ M * ‖h‖ ^ (n + 1)
    rw [iteratedDeriv_comp_add_smul hcd, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ (n + 1) f (x + t • h) (fun _ ↦ h)‖
        ≤ ‖iteratedFDeriv ℝ (n + 1) f (x + t • h)‖ * ∏ _i : Fin (n + 1), ‖h‖ :=
          (iteratedFDeriv ℝ (n + 1) f (x + t • h)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ (n + 1) f (x + t • h)‖ * ‖h‖ ^ (n + 1) := by simp
      _ ≤ M * ‖h‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hM t ht') (pow_nonneg (norm_nonneg h) _)
  simpa [g] using TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := n)
    (M := M * ‖h‖ ^ (n + 1)) (x₀ := 0) (x := 1) hg_cd hg_bd

/-- Zeroth-order directional Taylor (mean-value) bound along a segment inside an open set `U`
where `f` is $C^1$. -/
theorem abs_sub_le_of_fderiv_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {x h : EuclideanSpace ℝ (Fin d)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • h)‖ ≤ M) :
    |f (x + h) - f x| ≤ M * ‖h‖ := by
  have htay := abs_sub_taylorWithinEval_add_smul_le (n := 0) hU hf hseg fun t ht ↦ by
    simpa [norm_iteratedFDeriv_one] using hM t ht
  simpa [taylor_within_zero_eval] using htay

/-- First-order directional Taylor remainder bound along a segment inside an open set `U` where
`f` is $C^2$. -/
theorem abs_sub_taylor_one_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x h : EuclideanSpace ℝ (Fin d)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ ≤ M) :
    |f (x + h) - (f x + fderiv ℝ f x h)| ≤ M * ‖h‖ ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • h)
  have hcd0 : ContDiffAt ℝ 1 f (x + (0 : ℝ) • h) :=
    (hf.contDiffAt (hU.mem_nhds (hseg 0 (Set.left_mem_Icc.mpr zero_le_one)))).of_le (by norm_num)
  have hd0 : deriv g 0 = fderiv ℝ f x h := by
    simpa [g, iteratedDeriv_one, iteratedFDeriv_one_apply] using
      iteratedDeriv_comp_add_smul (m := 1) hcd0
  have hpoly : taylorWithinEval g 1 Set.univ 0 1 = f x + fderiv ℝ f x h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, hd0]; simp [g, Nat.factorial]
  have htay := abs_sub_taylorWithinEval_add_smul_le (n := 1) hU hf hseg hM
  change |f (x + h) - taylorWithinEval g 1 Set.univ 0 1| ≤ _ at htay
  rw [hpoly] at htay; simpa [Nat.factorial] using htay

/-- Second-order directional Taylor remainder bound along a segment inside an open set `U` where
`f` is $C^3$. -/
theorem abs_sub_taylor_two_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    {x h : EuclideanSpace ℝ (Fin d)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • h)‖ ≤ M) :
    |f (x + h) - (f x + fderiv ℝ f x h +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ ↦ h))| ≤
      M * ‖h‖ ^ 3 / 6 := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • h)
  have hcd0 : ContDiffAt ℝ 2 f (x + (0 : ℝ) • h) :=
    (hf.contDiffAt (hU.mem_nhds (hseg 0 (Set.left_mem_Icc.mpr zero_le_one)))).of_le (by norm_num)
  have hd1 : deriv g 0 = fderiv ℝ f x h := by
    simpa [g, iteratedDeriv_one, iteratedFDeriv_one_apply] using
      iteratedDeriv_comp_add_smul (m := 1) (hcd0.of_le (by norm_num))
  have hd2 : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 f x (fun _ ↦ h) := by
    simpa [g, iteratedDeriv_succ, iteratedDeriv_one] using
      iteratedDeriv_comp_add_smul (m := 2) hcd0
  have hpoly : taylorWithinEval g 2 Set.univ 0 1 =
      f x + fderiv ℝ f x h + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ ↦ h) := by
    rw [TauCeti.taylorWithinEval_univ_two, hd1, hd2]; simp [g]
  have htay := abs_sub_taylorWithinEval_add_smul_le (n := 2) hU hf hseg hM
  change |f (x + h) - taylorWithinEval g 2 Set.univ 0 1| ≤ _ at htay
  rw [hpoly] at htay; simpa [Nat.factorial] using htay

/-- Second-order directional Taylor bound specialized to $\varphi \in C^3(\overline{\Omega})$
using `c3Norm Ω φ`. -/
theorem abs_sub_taylor_two_le_c3Norm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ : IsC3OnClosure Ω φ) {x h : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ closure Ω) :
    |φ (x + h) - (φ x + fderiv ℝ φ x h +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ x (fun _ ↦ h))| ≤
      c3Norm Ω φ * ‖h‖ ^ 3 / 6 := by
  obtain ⟨U, hU_open, hKU, hφU⟩ := hφ
  exact abs_sub_taylor_two_le hU_open hφU (fun t ht ↦ hKU (hseg t ht)) fun t ht ↦
    norm_iteratedFDeriv_le_c3Norm hΩ_bdd ⟨U, hU_open, hKU, hφU⟩ (k := 3) le_rfl (hseg t ht)

/-- Every coordinate projection $x \mapsto x_k$ belongs to $C^3(\overline{S})$ for any set $S$. -/
theorem isC3OnClosure_coordProj {d : ℕ} (k : Fin d) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsC3OnClosure S (fun x ↦ x k) := by
  let projLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
  exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, (projLM.contDiff.of_le le_top).contDiffOn⟩

/-- Upper bound `c3Norm S (fun x ↦ x k) ≤ R + 1` whenever $S \subseteq B(0, R)$ with $R > 0$. -/
theorem c3Norm_coordProj_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hR : 0 < R) (hS : S ⊆ Metric.ball 0 R) (k : Fin d) :
    c3Norm S (fun x ↦ x k) ≤ R + 1 := by
  let projLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
  have hproj_norm : ‖projLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [projLM, one_mul] using PiLp.norm_apply_le x k
  have hcl : closure S ⊆ Metric.closedBall 0 R :=
    closure_minimal (hS.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hsup_le : ∀ (m : ℕ) (B : ℝ), 0 ≤ B →
      (∀ x ∈ closure S, ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖ ≤ B) →
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖) ''
        closure S) ≤ B := by
    intro m B hB0 hB
    rcases Set.eq_empty_or_nonempty (closure S) with hemp | hne
    · simpa [hemp] using hB0
    · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hB x hx)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) = projLM := rfl
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) = fun _ ↦ projLM :=
    funext fun x ↦ by rw [hfun, projLM.fderiv]
  have h0 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 0 (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖) ''
      closure S) ≤ R := by
    refine hsup_le 0 R hR.le fun x hx ↦ ?_
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl hx
    exact (PiLp.norm_apply_le x k).trans hx_norm
  have h1 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖) ''
      closure S) ≤ 1 := by
    refine hsup_le 1 1 zero_le_one fun x _ ↦ ?_
    rw [norm_iteratedFDeriv_one, hfderiv]
    exact hproj_norm
  have h2 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖) ''
      closure S) ≤ 0 := by
    refine hsup_le 2 0 le_rfl fun x _ ↦ ?_
    rw [← norm_iteratedFDeriv_fderiv, hfderiv, norm_iteratedFDeriv_one, fderiv_const_apply,
      norm_zero]
  have h3 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 3 (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x‖) ''
      closure S) ≤ 0 := by
    refine hsup_le 3 0 le_rfl fun x _ ↦ ?_
    rw [← norm_iteratedFDeriv_fderiv, hfderiv, iteratedFDeriv_const_of_ne (by norm_num),
      Pi.zero_apply, norm_zero]
  rw [c3Norm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  linarith

end Papers.arxiv_2104_10837
