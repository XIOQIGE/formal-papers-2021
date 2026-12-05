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

public import Papers.arxiv_2106_13307.HelmholtzKernel
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Exterior Helmholtz PDE, Minimum Principle, and Far-Field Asymptotics

Exterior `C^∞`/`C²` regularity and screened Poisson PDE `(1/2) Δ u = μ u` for `helmholtzKernel`
and `helmholtzConv`, the exterior elliptic minimum principle and lower comparison bound against
`c₀ K_μ`, and the directional far-field amplitude `helmholtzFarField` and asymptotic expansion at
spatial infinity from Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a
Potential* (`arXiv:2106.13307v2`).

## Main declarations

* `Papers.«arxiv-2106.13307».contDiffOn_helmholtzKernel`, `laplacian_helmholtzKernel`: punctured
  smoothness and Helmholtz PDE `(1/2) Δ K_μ = μ K_μ` away from `0`.
* `Papers.«arxiv-2106.13307».tendsto_helmholtzConv_cocompact`, `contDiffOn_helmholtzConv`,
  `laplacian_helmholtzConv`: cocompact decay, exterior `C²` smoothness, and exterior Helmholtz PDE
  for `K_μ ⋆ g`.
* `Papers.«arxiv-2106.13307».nonneg_of_laplacian_le_mul_exterior`,
  `exists_helmholtzKernel_mul_le_helmholtzConv`: exterior elliptic minimum principle and lower
  comparison bound `c₀ K_μ(x) ≤ (K_μ ⋆ g)(x)` for `‖x‖ ≥ R`.
* `Papers.«arxiv-2106.13307».helmholtzFarField`, `helmholtzConv_asymptotic_atInfty`,
  `exists_le_helmholtzFarField`: directional far-field amplitude, asymptotic expansion at spatial
  infinity, and uniform strict positivity on the unit sphere.

## Source correspondence

* `main.tex` (`arXiv:2106.13307v2`), Sections 1–2 (`\label{ppsi}`,
  `\label{intrep}`).

## Formalization notes

No source adjustments were needed in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

section ExteriorPDEAndComparison

variable {d : ℕ}

private lemma tendsto_const_mul_exp_neg_mul_norm_cocompact {c s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-s * ‖x‖))
      (Filter.cocompact _) (𝓝 0) := by
  simpa [neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hs tendsto_norm_cocompact_atTop)).const_mul c

private lemma bessel_radial_profile_contDiffOn (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ u ^ (-ν / 2) * Real.besselK ν (s * Real.sqrt u)) (Set.Ioi 0) :=
  (contDiffOn_id.rpow_const_of_ne fun _ hu ↦ ne_of_gt hu).mul
    ((Real.contDiffOn_besselK_Ioi ν).comp
      (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hu ↦ ne_of_gt hu))
      fun _ hu ↦ mul_pos hs (Real.sqrt_pos.mpr hu))

private lemma hasDerivAt_bessel_radial_profile (ν : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun w : ℝ ↦ w ^ (-ν / 2) * Real.besselK ν (s * Real.sqrt w))
      (-(s / 2) * (u ^ (-(ν + 1) / 2) * Real.besselK (ν + 1) (s * Real.sqrt u))) u := by
  set z := s * Real.sqrt u
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hz : 0 < z := mul_pos hs hsu
  have hd_K := ((Real.hasDerivAt_besselK ν hz).comp u
    ((Real.hasDerivAt_sqrt hu.ne').const_mul s)).congr_deriv
    (by rw [← (Real.hasDerivAt_besselK ν hz).deriv, Real.deriv_besselK ν hz])
  refine ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul hd_K).congr_deriv ?_
  have hu1 : u ^ (-ν / 2 - 1) = u ^ (-ν / 2) * u⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_neg_one]
  have hu2 : u ^ (-ν / 2) * (Real.sqrt u)⁻¹ = u ^ (-(ν + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring
  have hterm1 : -ν / 2 * u ^ (-ν / 2 - 1) * Real.besselK ν z +
      u ^ (-ν / 2) * (ν / z * Real.besselK ν z * (s * (2 * Real.sqrt u)⁻¹)) = 0 := by
    dsimp [z]; rw [hu1]; field_simp [hs.ne', hsu.ne', hu.ne']; rw [Real.sq_sqrt hu.le]; ring
  have hterm2 : u ^ (-ν / 2) * (Real.besselK (ν + 1) z * (s * (2 * Real.sqrt u)⁻¹)) =
      (s / 2) * (u ^ (-(ν + 1) / 2) * Real.besselK (ν + 1) z) := by
    rw [← hu2]; field_simp [hsu.ne']
  dsimp only [Function.comp_apply]
  rw [one_div, show s * Real.sqrt u = z from rfl]
  linear_combination hterm1 - hterm2

private lemma helmholtzKernel_eq_radial_profile {mu : ℝ} (hmu : 0 < mu)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    helmholtzKernel mu y =
      (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt (2 * mu)) ^ ((d : ℝ) / 2 - 1)) *
        ((‖y‖ ^ 2) ^ (-((d : ℝ) / 2 - 1) / 2) *
          Real.besselK ((d : ℝ) / 2 - 1) (Real.sqrt (2 * mu) * Real.sqrt (‖y‖ ^ 2))) := by
  have hs : 0 < Real.sqrt (2 * mu) := Real.sqrt_pos.mpr (by positivity)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [helmholtzKernel_eq_besselK hmu hy, Real.sqrt_sq hny.le, ← Real.rpow_natCast ‖y‖ 2,
    ← Real.rpow_mul hny.le, Real.div_rpow hny.le hs.le, div_eq_mul_inv (‖y‖ ^ _),
    ← Real.rpow_neg hs.le,
    show ((2 : ℕ) : ℝ) * (-((d : ℝ) / 2 - 1) / 2) = 1 - (d : ℝ) / 2 by push_cast; ring,
    show -(1 - (d : ℝ) / 2) = (d : ℝ) / 2 - 1 by ring]; ring

/-- Smoothness (`C^∞`) of `helmholtzKernel mu` away from the origin on `ℝᵈ`. -/
theorem contDiffOn_helmholtzKernel (mu : ℝ) :
    ContDiffOn ℝ ∞ (helmholtzKernel (d := d) mu) {x | x ≠ 0} := by
  by_cases hmu : 0 < mu
  · set s := Real.sqrt (2 * mu)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    set c := 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 1)
    refine ((contDiffOn_const (c := c)).mul ((bessel_radial_profile_contDiffOn ((d : ℝ) / 2 - 1)
      hs).comp (contDiff_norm_sq ℝ).contDiffOn
        fun _ hy ↦ sq_pos_of_pos (norm_pos_iff.mpr hy))).congr
      fun y hy ↦ helmholtzKernel_eq_radial_profile hmu hy
  · rw [show helmholtzKernel (d := d) mu = fun _ ↦ 0 from
      funext (helmholtzKernel_of_nonpos (le_of_not_gt hmu))]
    exact contDiffOn_const

/-- Away from the origin, `helmholtzKernel mu` solves `(1/2) Δ K_μ(x) = μ K_μ(x)` for `0 < mu`. -/
theorem laplacian_helmholtzKernel {mu : ℝ} (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (1 / 2 : ℝ) * Δ (helmholtzKernel mu) x = mu * helmholtzKernel mu x := by
  let E := EuclideanSpace ℝ (Fin d)
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set ν := (d : ℝ) / 2 - 1
  set c := 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ν
  let G : ℝ → ℝ → ℝ := fun μ' u ↦ u ^ (-μ' / 2) * Real.besselK μ' (s * Real.sqrt u)
  let F : ℝ → ℝ := fun u ↦ c * G ν u
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hqx : 0 < q x := sq_pos_of_pos hnx
  have hev : helmholtzKernel mu =ᶠ[𝓝 x] (F ∘ q) := by
    filter_upwards [(isOpen_ne (x := (0 : E))).mem_nhds hx] with y hy
    exact helmholtzKernel_eq_radial_profile hmu hy
  have hF_cd : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_const.mul (((bessel_radial_profile_contDiffOn ν hs).contDiffAt
      (isOpen_Ioi.mem_nhds hqx)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))
  have hdF_ev : deriv F =ᶠ[𝓝 (q x)] fun u ↦ -(c * (s / 2)) * G (ν + 1) u := by
    filter_upwards [eventually_gt_nhds hqx] with u hu
    exact (((hasDerivAt_bessel_radial_profile ν hs hu).const_mul c).congr_deriv (by ring)).deriv
  have hd2F : deriv (deriv F) (q x) = c * (s ^ 2 / 4) * G (ν + 2) (q x) := by
    rw [hdF_ev.deriv_eq]
    refine (((hasDerivAt_bessel_radial_profile (ν + 1) hs hqx).const_mul
      (-(c * (s / 2)))).congr_deriv ?_).deriv
    rw [show ν + 1 + 1 = ν + 2 by ring]; ring
  have hgrad_q : ‖gradient q x‖ ^ 2 = 4 * q x := by
    have hgq : gradient q x = (2 : ℝ) • x := by
      simpa [q] using TauCeti.gradient_norm_sq_sub (0 : E) x
    rw [hgq, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hfd_ev : fderiv ℝ (helmholtzKernel mu) =ᶠ[𝓝 x] fderiv ℝ (F ∘ q) := by
    filter_upwards [(isOpen_ne (x := (0 : E))).mem_nhds hx] with y hy
    exact (Filter.eventuallyEq_of_mem ((isOpen_ne (x := (0 : E))).mem_nhds hy)
      fun w hw ↦ helmholtzKernel_eq_radial_profile hmu hw).fderiv_eq
  rw [show Δ (helmholtzKernel mu) x = Δ (F ∘ q) x by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd_ev.fderiv_eq],
    hF_cd.laplacian_comp (contDiff_norm_sq ℝ).contDiffAt, hd2F, hdF_ev.self_of_nhds,
    hgrad_q, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, hev.self_of_nhds]
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (ν + 1) (mul_pos hs (Real.sqrt_pos.mpr hqx))
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 - 1 = ν by ring, Real.sqrt_sq hnx.le] at hrec
  have hu_id1 : q x ^ (-(ν + 2) / 2) * q x = q x ^ (-ν / 2) := by
    nth_rw 2 [← Real.rpow_one (q x)]; rw [← Real.rpow_add hqx]; congr 1; ring
  have hu_id2 : q x ^ (-(ν + 1) / 2) = q x ^ (-ν / 2) * ‖x‖⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le, ← Real.rpow_mul hnx.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hnx]; congr 1; push_cast; ring
  dsimp only [Function.comp_apply, F, G]; rw [Real.sqrt_sq hnx.le]
  have hd_eq : (d : ℝ) = 2 * (ν + 1) := by dsimp [ν]; ring
  have hmain : c * (s ^ 2 / 4) * (q x ^ (-(ν + 2) / 2) * Real.besselK (ν + 2) (s * ‖x‖)) *
        (4 * q x) +
      -(c * (s / 2)) * (q x ^ (-(ν + 1) / 2) * Real.besselK (ν + 1) (s * ‖x‖)) * (2 * (d : ℝ)) =
      c * s ^ 2 * (q x ^ (-ν / 2) * Real.besselK ν (s * ‖x‖)) := by
    calc _ = c * s ^ 2 * (q x ^ (-(ν + 2) / 2) * q x) * Real.besselK (ν + 2) (s * ‖x‖) -
            c * s * (2 * (ν + 1)) * (q x ^ (-ν / 2) * ‖x‖⁻¹) *
              Real.besselK (ν + 1) (s * ‖x‖) := by rw [hu_id2, hd_eq]; ring
      _ = c * s ^ 2 * q x ^ (-ν / 2) *
            (Real.besselK (ν + 2) (s * ‖x‖) -
              2 * (ν + 1) / (s * ‖x‖) * Real.besselK (ν + 1) (s * ‖x‖)) := by
          rw [hu_id1]; field_simp [hs.ne', hnx.ne']
      _ = c * s ^ 2 * (q x ^ (-ν / 2) * Real.besselK ν (s * ‖x‖)) := by
          rw [show Real.besselK (ν + 2) (s * ‖x‖) -
              2 * (ν + 1) / (s * ‖x‖) * Real.besselK (ν + 1) (s * ‖x‖) =
              Real.besselK ν (s * ‖x‖) by linarith [hrec]]; ring
  rw [hmain]; dsimp [s]; rw [Real.sq_sqrt (by positivity)]; ring

private lemma helmholtzConv_eq_setIntegral_closedBall {mu R₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzConv mu g x =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        helmholtzKernel mu (x - z) * g z := by
  rw [helmholtzConv_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; rw [hsupp z hz, mul_zero]]

/-- Decay of `helmholtzConv mu g` to `0` along the cocompact filter for `0 < mu` and measurable
bounded compactly supported `g`. -/
theorem tendsto_helmholtzConv_cocompact {mu M R₀ : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0) :
    Tendsto (helmholtzConv mu g) (Filter.cocompact _) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hd : d = 0
  · subst hd; rw [Filter.cocompact_eq_bot]; exact tendsto_bot
  · obtain ⟨C, hC, hbd⟩ := exists_helmholtzKernel_le_of_norm_ge (d := d) hmu zero_lt_one
    set s := Real.sqrt (2 * mu)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    set B := C * M * Real.exp (s * R₀) *
      (volume : Measure E).real (Metric.closedBall (0 : E) R₀)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_mul_exp_neg_mul_norm_cocompact (c := B) hs))
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (R₀ + 1))]
      with x hx
    rw [helmholtzConv_eq_setIntegral_closedBall hsupp x]
    have hint := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E))
      (f := fun z : E ↦ helmholtzKernel mu (x - z) * g z)
      (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := R₀))
      (C := C * Real.exp (s * R₀) * Real.exp (-s * ‖x‖) * M) fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hxz1 : 1 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hrpow : ‖x - z‖ ^ ((1 - (d : ℝ)) / 2) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hxz1 (by linarith)).trans_eq (Real.rpow_zero _)
      have hexp_le : Real.exp (-s * ‖x - z‖) ≤ Real.exp (s * R₀) * Real.exp (-s * ‖x‖) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have := norm_sub_norm_le x z; nlinarith
      have hK_le : helmholtzKernel mu (x - z) ≤ C * Real.exp (s * R₀) * Real.exp (-s * ‖x‖) :=
        (hbd (x - z) hxz1).trans <| (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hC.le hrpow) (Real.exp_pos _).le).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le hC.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzKernel_nonneg mu _)]
      exact mul_le_mul hK_le (hM z) (abs_nonneg _) (by positivity)
    exact hint.trans_eq (by dsimp [B]; ring)

private lemma isFiniteMeasure_comap_closedBall (R₀ : ℝ) :
    IsFiniteMeasure (volume.comap ((↑) :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ → EuclideanSpace ℝ (Fin d))) :=
  ⟨by rw [comap_subtype_coe_apply measurableSet_closedBall, Set.image_univ, Subtype.range_coe]
      exact measure_closedBall_lt_top⟩

private lemma integrable_comap_closedBall {M : ℝ} (R₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M) :
    Integrable (fun z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ↦ g z)
      (volume.comap ((↑) :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ → EuclideanSpace ℝ (Fin d))) := by
  have := isFiniteMeasure_comap_closedBall (d := d) R₀
  exact (integrable_const M).mono' (hg.comp measurable_subtype_coe).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hM z))

/-- Smoothness (`C²`) of `helmholtzConv mu g` on the exterior domain `{x | R₀ < ‖x‖}` when `g` is
measurable, bounded, and vanishes outside `closedBall 0 R₀`. -/
theorem contDiffOn_helmholtzConv {mu M R₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0) :
    ContDiffOn ℝ 2 (helmholtzConv mu g) {x | R₀ < ‖x‖} := by
  let E := EuclideanSpace ℝ (Fin d)
  let D := Metric.closedBall (0 : E) R₀
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R₀)
  have : IsFiniteMeasure (volume.comap ((↑) : D → E)) := isFiniteMeasure_comap_closedBall R₀
  let W : Set (E × E) := {q | q.1 - q.2 ≠ 0}
  have hW : IsOpen W := (isOpen_ne (x := (0 : E))).preimage (continuous_fst.sub continuous_snd)
  have hFW : ContDiffOn ℝ 2 (fun q : E × E ↦ helmholtzKernel mu (q.1 - q.2)) W :=
    ((contDiffOn_helmholtzKernel (d := d) mu).of_le (by norm_num)).comp
      (contDiff_fst.sub contDiff_snd).contDiffOn fun _ hq ↦ hq
  have hUW : ∀ x ∈ ({x : E | R₀ < ‖x‖} : Set E), ∀ z : D, (x, (z : E)) ∈ W := by
    intro x (hx : R₀ < ‖x‖) z
    have hz : ‖(z : E)‖ ≤ R₀ := mem_closedBall_zero_iff.mp z.2
    exact sub_ne_zero.mpr fun hxz ↦ by change x = (z : E) at hxz; rw [hxz] at hx; linarith
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 2)
    (integrable_comap_closedBall R₀ hg hM) continuous_subtype_val hW hFW hUW).congr fun x _ ↦ ?_
  rw [helmholtzConv_eq_setIntegral_closedBall hsupp x,
    ← integral_subtype_comap measurableSet_closedBall (fun z ↦ helmholtzKernel mu (x - z) * g z)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Exterior Helmholtz PDE `(1/2) Δ(K_μ ⋆ g)(x) = μ (K_μ ⋆ g)(x)` for `0 < mu` and `R₀ < ‖x‖` when
`g` is measurable, bounded, and vanishes outside `closedBall 0 R₀`. -/
theorem laplacian_helmholtzConv {mu M R₀ : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : R₀ < ‖x‖) :
    (1 / 2 : ℝ) * Δ (helmholtzConv mu g) x = mu * helmholtzConv mu g x := by
  let E := EuclideanSpace ℝ (Fin d)
  let D := Metric.closedBall (0 : E) R₀
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R₀)
  have : IsFiniteMeasure (volume.comap ((↑) : D → E)) := isFiniteMeasure_comap_closedBall R₀
  let W : Set (E × E) := {q | q.1 - q.2 ≠ 0}
  have hW : IsOpen W := (isOpen_ne (x := (0 : E))).preimage (continuous_fst.sub continuous_snd)
  have hFW : ContDiffOn ℝ 2 (fun q : E × E ↦ helmholtzKernel mu (q.1 - q.2)) W :=
    ((contDiffOn_helmholtzKernel (d := d) mu).of_le (by norm_num)).comp
      (contDiff_fst.sub contDiff_snd).contDiffOn fun _ hq ↦ hq
  have hxW : ∀ z : D, (x, (z : E)) ∈ W := fun z ↦ by
    have hz : ‖(z : E)‖ ≤ R₀ := mem_closedBall_zero_iff.mp z.2
    exact sub_ne_zero.mpr fun hxz ↦ by change x = (z : E) at hxz; rw [hxz] at hx; linarith
  have hfn : helmholtzConv mu g = fun y : E ↦
      ∫ z : D, g z • helmholtzKernel mu (y - (z : E)) ∂volume.comap ((↑) : D → E) := by
    ext y; rw [helmholtzConv_eq_setIntegral_closedBall hsupp y,
      ← integral_subtype_comap measurableSet_closedBall
        (fun z ↦ helmholtzKernel mu (y - z) * g z)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hfn, TauCeti.laplacian_integral_smul_of_contDiffOn (integrable_comap_closedBall R₀ hg hM)
    continuous_subtype_val hW hFW hxW, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have htr : Δ (fun y : E ↦ helmholtzKernel mu (y - (z : E))) x =
      Δ (helmholtzKernel mu) (x - (z : E)) := by
    simpa [sub_eq_add_neg] using
      congrFun (TauCeti.laplacian_comp_add_right (helmholtzKernel mu) (-(z : E))) x
  rw [htr, smul_eq_mul, smul_eq_mul]
  linear_combination (g z) * laplacian_helmholtzKernel hmu (hxW z)

/-- Exterior elliptic minimum principle for `(1/2) Δ u ≤ μ u` (`μ > 0`): if `u` is continuous on
`{x | R ≤ ‖x‖}`, `C²` on `{x | R < ‖x‖}`, vanishes along `cocompact`, satisfies
`(1/2) Δ u(x) ≤ μ u(x)` for `R < ‖x‖`, and `0 ≤ u(x)` on the sphere `‖x‖ = R`, then `0 ≤ u(x)` for
all `R ≤ ‖x‖`. -/
theorem nonneg_of_laplacian_le_mul_exterior {mu R : ℝ} (hmu : 0 < mu)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u {x | R ≤ ‖x‖})
    (hu_cd : ContDiffOn ℝ 2 u {x | R < ‖x‖}) (hu_inf : Tendsto u (Filter.cocompact _) (𝓝 0))
    (hu_pde : ∀ x, R < ‖x‖ → (1 / 2 : ℝ) * Δ u x ≤ mu * u x)
    (hu_bdry : ∀ x, ‖x‖ = R → 0 ≤ u x) :
    ∀ x, R ≤ ‖x‖ → 0 ≤ u x := by
  let E := EuclideanSpace ℝ (Fin d)
  intro x₀ hx₀
  by_contra hneg
  push Not at hneg
  set ε := -u x₀ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K₀, hK₀, hK₀_compl⟩ := Filter.mem_cocompact.mp
    (by simpa [Real.dist_eq] using hu_inf.eventually (Metric.ball_mem_nhds 0 hε) :
      ∀ᶠ x : E in Filter.cocompact E, |u x| < ε)
  obtain ⟨R_K, hR_K⟩ := hK₀.isBounded.subset_closedBall (0 : E)
  set R₁ := max (‖x₀‖ + 1) (max (R + 1) (R_K + 1))
  have hx₀_lt : ‖x₀‖ < R₁ := lt_of_lt_of_le (lt_add_one ‖x₀‖) (le_max_left _ _)
  set A : Set E := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ R₁}
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E) R₁).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun x hx ↦ by simpa using hx.2
  obtain ⟨x_min, hx_minA, hmin⟩ := hA_comp.exists_isMinOn ⟨x₀, ⟨hx₀, hx₀_lt.le⟩⟩
    (hu_cont.mono fun x hx ↦ hx.1)
  have hu_xmin_le : u x_min ≤ u x₀ := hmin ⟨hx₀, hx₀_lt.le⟩
  have hu_xmin_neg : u x_min < 0 := hu_xmin_le.trans_lt hneg
  have hne_R : ‖x_min‖ ≠ R := fun hEq ↦ (hu_bdry x_min hEq).not_gt hu_xmin_neg
  have hne_R₁ : ‖x_min‖ ≠ R₁ := fun hEq ↦ by
    have hnotK : x_min ∉ K₀ := fun hm ↦ by
      have hb : ‖x_min‖ ≤ R_K := by simpa using hR_K hm
      have hR_K_lt : R_K < R₁ := lt_of_lt_of_le (lt_add_one R_K)
        ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have hlt : |u x_min| < ε := hK₀_compl hnotK
    have hlb := (abs_lt.mp hlt).1
    dsimp [ε] at hlb
    linarith
  have hopen : IsOpen {x : E | R < ‖x‖ ∧ ‖x‖ < R₁} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem_open : x_min ∈ {x : E | R < ‖x‖ ∧ ‖x‖ < R₁} :=
    ⟨lt_of_le_of_ne hx_minA.1 hne_R.symm, lt_of_le_of_ne hx_minA.2 hne_R₁⟩
  have hloc : IsLocalMin u x_min :=
    (hmin.of_subset (s := {x : E | R < ‖x‖ ∧ ‖x‖ < R₁})
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩).isLocalMin (hopen.mem_nhds hmem_open)
  have hlap_nn : 0 ≤ Δ u x_min := TauCeti.laplacian_nonneg_of_isLocalMin
    (hu_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hmem_open.1)) hloc
  have hpde := hu_pde x_min hmem_open.1
  nlinarith

/-- Exterior lower comparison bound: if `[NeZero d]`, `0 < mu`, `0 ≤ R₀ < R`, `g` is measurable,
bounded, and vanishes outside `closedBall 0 R₀`, and `0 < (K_μ ⋆ g)(x)` on the sphere `‖x‖ = R`,
then there exists `c₀ > 0` such that `c₀ K_μ(x) ≤ (K_μ ⋆ g)(x)` for all `R ≤ ‖x‖`. -/
theorem exists_helmholtzKernel_mul_le_helmholtzConv [NeZero d] {mu M R₀ R : ℝ}
    (hmu : 0 < mu) (hR₀ : 0 ≤ R₀) (hRR₀ : R₀ < R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0)
    (hpos : ∀ x, ‖x‖ = R → 0 < helmholtzConv mu g x) :
    ∃ c₀ > 0, ∀ x, R ≤ ‖x‖ → c₀ * helmholtzKernel mu x ≤ helmholtzConv mu g x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR : 0 < R := hR₀.trans_lt hRR₀
  let S : Set E := Metric.sphere (0 : E) R
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hS_ne : S.Nonempty := ⟨R • b i₀, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, b.norm_eq_one i₀, mul_one,
      Real.norm_eq_abs, abs_of_pos hR]⟩
  obtain ⟨x_min, hx_minS, hminS⟩ := (isCompact_sphere (0 : E) R).exists_isMinOn hS_ne
    (continuous_helmholtzConv hmu hg hM).continuousOn
  have hx_norm : ‖x_min‖ = R := by simpa [S] using hx_minS
  have hK_pos : 0 < helmholtzKernel mu x_min :=
    helmholtzKernel_pos hmu (norm_pos_iff.mp (hx_norm.symm ▸ hR))
  set c₀ := helmholtzConv mu g x_min / helmholtzKernel mu x_min
  have hc₀ : 0 < c₀ := div_pos (hpos x_min hx_norm) hK_pos
  refine ⟨c₀, hc₀, fun x hx ↦ ?_⟩
  suffices h : 0 ≤ (fun y : E ↦ helmholtzConv mu g y - c₀ * helmholtzKernel mu y) x by linarith
  refine nonneg_of_laplacian_le_mul_exterior (u := fun y : E ↦
      helmholtzConv mu g y - c₀ * helmholtzKernel mu y) hmu ?_ ?_ ?_ ?_ ?_ x hx
  · exact (continuous_helmholtzConv hmu hg hM).continuousOn.sub
      (continuousOn_const.mul ((contDiffOn_helmholtzKernel mu).continuousOn.mono
        fun y (hy : R ≤ ‖y‖) ↦ norm_pos_iff.mp (hR.trans_le hy)))
  · exact ((contDiffOn_helmholtzConv hg hM hsupp).mono
      (Set.subset_def.mpr fun y hy ↦ (hRR₀.trans hy : R₀ < ‖y‖))).sub
      (contDiffOn_const.mul (((contDiffOn_helmholtzKernel mu).of_le (by norm_num)).mono
        fun y (hy : R < ‖y‖) ↦ norm_pos_iff.mp (hR.trans hy)))
  · simpa using (tendsto_helmholtzConv_cocompact hmu hg hM hsupp).sub
      ((tendsto_helmholtzKernel_cocompact mu).const_mul c₀)
  · intro y (hy : R < ‖y‖)
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hR.trans hy)
    have hc1 : ContDiffAt ℝ 2 (helmholtzConv mu g) y :=
      (contDiffOn_helmholtzConv hg hM hsupp).contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hRR₀.trans hy))
    have hc2 : ContDiffAt ℝ 2 (helmholtzKernel mu) y :=
      ((contDiffOn_helmholtzKernel mu).of_le (by norm_num)).contDiffAt
        ((isOpen_ne (x := (0 : E))).mem_nhds hy0)
    have hc2' : ContDiffAt ℝ 2 (c₀ • helmholtzKernel mu) y := hc2.const_smul c₀
    have hfn_eq : (fun w : E ↦ helmholtzConv mu g w - c₀ * helmholtzKernel mu w) =
        helmholtzConv mu g - c₀ • helmholtzKernel mu :=
      funext fun _ ↦ rfl
    have hlap_sub : Δ (fun w : E ↦ helmholtzConv mu g w - c₀ * helmholtzKernel mu w) y =
        Δ (helmholtzConv mu g) y - c₀ * Δ (helmholtzKernel mu) y := by
      rw [hfn_eq, hc1.laplacian_sub hc2', laplacian_smul c₀ hc2, smul_eq_mul]
    have h1 := laplacian_helmholtzConv hmu hg hM hsupp (hRR₀.trans hy)
    have h2 := laplacian_helmholtzKernel hmu hy0
    exact le_of_eq (by rw [hlap_sub]; linear_combination h1 - c₀ * h2)
  · intro y hy
    have hK_eq : helmholtzKernel mu y = helmholtzKernel mu x_min :=
      helmholtzKernel_eq_of_norm_eq mu (hy.trans hx_norm.symm)
    have hc_mul : c₀ * helmholtzKernel mu y = helmholtzConv mu g x_min := by
      rw [hK_eq]; exact div_mul_cancel₀ _ hK_pos.ne'
    have hle : helmholtzConv mu g x_min ≤ helmholtzConv mu g y :=
      hminS (by simpa [S] using hy)
    linarith [hle, hc_mul]

end ExteriorPDEAndComparison

section FarFieldAsymptotics

variable {d : ℕ}

/-- Directional far-field amplitude of `K_μ ⋆ g` at spatial infinity:
`A_μ(g, α) = (2π)^{(1-d)/2} (2μ)^{(d-3)/4} ∫ z, exp(√(2μ) ⟪α, z⟫) g(z) dz`. -/
def helmholtzFarField (mu : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (dir : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
    ∫ z, Real.exp (Real.sqrt (2 * mu) * ⟪dir, z⟫_ℝ) * g z

/-- Defining formula for `helmholtzFarField`. -/
theorem helmholtzFarField_def (mu : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (dir : EuclideanSpace ℝ (Fin d)) :
    helmholtzFarField mu g dir =
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
        ∫ z, Real.exp (Real.sqrt (2 * mu) * ⟪dir, z⟫_ℝ) * g z := by rfl

private lemma abs_exp_sub_one_le {t B : ℝ} (hB : 0 ≤ B) (ht : |t| ≤ B) :
    |Real.exp t - 1| ≤ Real.exp B * |t| := by
  have hd : ∀ u ∈ Set.Icc (min 0 t) (max 0 t),
      HasDerivWithinAt Real.exp (Real.exp u) (Set.Icc (min 0 t) (max 0 t)) u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Ico (min 0 t) (max 0 t), ‖Real.exp u‖ ≤ Real.exp B := fun u hu ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos u).le]
    exact Real.exp_le_exp.mpr (hu.2.le.trans (max_le hB (le_abs_self t |>.trans ht)))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd (max 0 t) ⟨min_le_max, le_rfl⟩
  rcases le_total 0 t with ht0 | ht0
  · rw [min_eq_left ht0, max_eq_right ht0, Real.exp_zero, sub_zero] at hmvt
    rw [abs_of_nonneg ht0]; simpa [Real.norm_eq_abs] using hmvt
  · rw [min_eq_right ht0, max_eq_left ht0, Real.exp_zero, zero_sub] at hmvt
    rw [← abs_neg, neg_sub, abs_of_nonpos ht0]; simpa [Real.norm_eq_abs] using hmvt

private lemma abs_rpow_sub_rpow_le {p u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u ^ p - v ^ p| ≤ |p| * max ((min u v) ^ (p - 1)) ((max u v) ^ (p - 1)) * |u - v| := by
  set a := min u v
  set b := max u v
  have ha : 0 < a := lt_min hu hv
  have hd : ∀ w ∈ Set.Icc a b,
      HasDerivWithinAt (fun y : ℝ ↦ y ^ p) (p * w ^ (p - 1)) (Set.Icc a b) w := fun w hw ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hw.1).ne')).hasDerivWithinAt
  have hbd : ∀ w ∈ Set.Ico a b, ‖p * w ^ (p - 1)‖ ≤
      |p| * max (a ^ (p - 1)) (b ^ (p - 1)) := fun w hw ↦ by
    have hw_pos : 0 < w := ha.trans_le hw.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
    rcases le_or_gt 0 (p - 1) with hp | hp
    · exact (Real.rpow_le_rpow hw_pos.le hw.2.le hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hw.1 hp.le).trans (le_max_left _ _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd b ⟨min_le_max, le_rfl⟩
  rcases le_total u v with huv | huv
  · rw [← abs_neg, neg_sub, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    simpa [Real.norm_eq_abs, a, b, min_eq_left huv, max_eq_right huv] using hmvt
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    simpa [Real.norm_eq_abs, a, b, min_eq_right huv, max_eq_left huv] using hmvt

/-- Directional asymptotic expansion of `helmholtzConv mu g` at spatial infinity: for `[NeZero d]`,
`0 < mu`, `0 ≤ R₀`, and `g` measurable, bounded (`|g| ≤ M`), and vanishing outside
`closedBall 0 R₀`, there exist `X₀ ≥ R₀ + 1` and `C > 0` such that for all `‖x‖ ≥ X₀`,
`|(K_μ ⋆ g)(x) - helmholtzFarField mu g (unitDir x) * ‖x‖^{(1-d)/2} * exp(-√(2μ) ‖x‖)|` is bounded
by `C * ‖x‖^{(1-d)/2 - 1} * exp(-√(2μ) ‖x‖)`. -/
theorem helmholtzConv_asymptotic_atInfty [NeZero d] {mu M R₀ : ℝ}
    (hmu : 0 < mu) (hR₀ : 0 ≤ R₀)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0) :
    ∃ X₀ ≥ R₀ + 1, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), X₀ ≤ ‖x‖ →
      |helmholtzConv mu g x -
          helmholtzFarField mu g (unitDir x) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
            Real.exp (-Real.sqrt (2 * mu) * ‖x‖)| ≤
        C * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C_K, hC_K, hbd_K⟩ := exists_abs_helmholtzKernel_sub_leading_le (d := d) hmu
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set A₀ := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4)
  have hA₀ : 0 < A₀ := by positivity
  set p := (1 - (d : ℝ)) / 2
  have hp_le : p ≤ 0 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    dsimp [p]; linarith
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  set X₀ := max (R₀ + 1) (max (4 * R₀ + 2) (2 * s⁻¹))
  set V₀ := (volume : Measure E).real (Metric.closedBall (0 : E) R₀)
  set C₁ := C_K * (2 : ℝ) ^ (1 - p) * Real.exp (s * R₀)
  set C₂ := A₀ * |p| * (2 : ℝ) ^ (1 - p) * R₀ * Real.exp (s * R₀)
  set C₃ := A₀ * Real.exp (s * R₀) * Real.exp (2 * s * R₀ ^ 2) * (2 * s * R₀ ^ 2)
  set C_tot := (C₁ + C₂ + C₃) * (M + 1) * (V₀ + 1) + 1
  have hC_tot : 0 < C_tot := by have hV₀ : 0 ≤ V₀ := measureReal_nonneg; positivity
  refine ⟨X₀, le_max_left _ _, C_tot, hC_tot, fun x hx_ge ↦ ?_⟩
  have hx_4R : 4 * R₀ + 2 ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
  have hx_2s : 2 * s⁻¹ ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge
  have hnx : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hnx
  let D : Set E := Metric.closedBall (0 : E) R₀
  have hff_D : helmholtzFarField mu g (unitDir x) * ‖x‖ ^ p * Real.exp (-s * ‖x‖) =
      ∫ z in D, (A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ)) * g z := by
    rw [helmholtzFarField_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; rw [hsupp z hz, mul_zero]]
    change (A₀ * ∫ z in D, Real.exp (s * ⟪unitDir x, z⟫_ℝ) * g z) * ‖x‖ ^ p *
        Real.exp (-s * ‖x‖) = _
    rw [mul_assoc A₀, mul_comm (∫ z in D, _), ← mul_assoc A₀, mul_assoc (A₀ * ‖x‖ ^ p),
      mul_comm (∫ z in D, _), ← mul_assoc, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ by rw [Real.exp_add]; ring
  have hint2 : IntegrableOn
      (fun z : E ↦ (A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ)) * g z) D := by
    have hcont_exp : Continuous fun z : E ↦
        A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ) := by fun_prop
    refine (integrableOn_const (C := A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * R₀) * M)
      measure_closedBall_lt_top.ne).mono' (hcont_exp.measurable.mul hg |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hin : ⟪unitDir x, z⟫_ℝ ≤ R₀ := (real_inner_le_norm _ _).trans
      (by rw [norm_unitDir hx0, one_mul]; exact hz)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (by positivity)) (hM z) (abs_nonneg _) (by positivity)
  rw [helmholtzConv_eq_setIntegral_closedBall hsupp x, hff_D,
    ← integral_sub (integrable_helmholtzKernel_mul hmu hg hM x).integrableOn hint2]
  have hpt : ∀ z ∈ D,
      ‖helmholtzKernel mu (x - z) * g z -
          A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ) * g z‖ ≤
        ((C₁ + C₂ + C₃) * M * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hxz_lb : ‖x‖ / 2 ≤ ‖x - z‖ := by have := norm_sub_norm_le x z; linarith
    have hxz_pos : 0 < ‖x - z‖ := by linarith
    have hs_xz : 1 ≤ s * ‖x - z‖ := by
      have hs2 : 1 ≤ s * (‖x‖ / 2) := by
        have := mul_le_mul_of_nonneg_left hx_2s hs.le
        rw [← mul_assoc, mul_comm s 2, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one] at this
        linarith
      exact hs2.trans (mul_le_mul_of_nonneg_left hxz_lb hs.le)
    have hrpow_xz_p1 : ‖x - z‖ ^ (p - 1) ≤ (2 : ℝ) ^ (1 - p) * ‖x‖ ^ (p - 1) :=
      (Real.rpow_le_rpow_of_nonpos (half_pos hnx) hxz_lb (by linarith)).trans_eq
        (by rw [Real.div_rpow hnx.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              show -(p - 1) = 1 - p by ring, mul_comm])
    have hexp_xz : Real.exp (-s * ‖x - z‖) ≤ Real.exp (s * R₀) * Real.exp (-s * ‖x‖) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := norm_sub_norm_le x z; nlinarith
    have hT1 : |helmholtzKernel mu (x - z) - A₀ * ‖x - z‖ ^ p * Real.exp (-s * ‖x - z‖)| ≤
        C₁ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by
      refine (hbd_K (x - z) hs_xz).trans ?_
      calc C_K * ‖x - z‖ ^ (p - 1) * Real.exp (-s * ‖x - z‖)
          ≤ C_K * ((2 : ℝ) ^ (1 - p) * ‖x‖ ^ (p - 1)) *
              (Real.exp (s * R₀) * Real.exp (-s * ‖x‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_xz_p1 hC_K.le) hexp_xz
              (Real.exp_pos _).le (by positivity)
        _ = C₁ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by dsimp [C₁]; ring
    have hT2 : |A₀ * ‖x - z‖ ^ p * Real.exp (-s * ‖x - z‖) -
          A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x - z‖)| ≤
        C₂ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by
      have hmvt := abs_rpow_sub_rpow_le (p := p) hxz_pos hnx
      have hmax_le : max (min ‖x - z‖ ‖x‖ ^ (p - 1)) (max ‖x - z‖ ‖x‖ ^ (p - 1)) ≤
          (2 : ℝ) ^ (1 - p) * ‖x‖ ^ (p - 1) := by
        rw [max_eq_left (Real.rpow_le_rpow_of_nonpos (lt_min hxz_pos hnx) min_le_max (by linarith))]
        exact (Real.rpow_le_rpow_of_nonpos (half_pos hnx)
          (le_min hxz_lb (half_le_self hnx.le)) (by linarith)).trans_eq
          (by rw [Real.div_rpow hnx.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                show -(p - 1) = 1 - p by ring, mul_comm])
      have hrpow_diff : |‖x - z‖ ^ p - ‖x‖ ^ p| ≤
          |p| * ((2 : ℝ) ^ (1 - p) * ‖x‖ ^ (p - 1)) * R₀ :=
        hmvt.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (abs_nonneg p))
          ((abs_norm_sub_norm_le (x - z) x).trans (by simpa [sub_sub_cancel_left] using hz))
          (abs_nonneg _) (by positivity))
      rw [show A₀ * ‖x - z‖ ^ p * Real.exp (-s * ‖x - z‖) -
            A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x - z‖) =
          A₀ * (‖x - z‖ ^ p - ‖x‖ ^ p) * Real.exp (-s * ‖x - z‖) by ring,
        abs_mul, abs_mul, abs_of_pos hA₀, abs_of_pos (Real.exp_pos _)]
      calc A₀ * |‖x - z‖ ^ p - ‖x‖ ^ p| * Real.exp (-s * ‖x - z‖)
          ≤ A₀ * (|p| * ((2 : ℝ) ^ (1 - p) * ‖x‖ ^ (p - 1)) * R₀) *
              (Real.exp (s * R₀) * Real.exp (-s * ‖x‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_diff hA₀.le) hexp_xz
              (Real.exp_pos _).le (by positivity)
        _ = C₂ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by dsimp [C₂]; ring
    have hT3 : |A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x - z‖) -
          A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ)| ≤
        C₃ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by
      set δ := s * (‖x‖ - ‖x - z‖ - ⟪unitDir x, z⟫_ℝ)
      have hδ_bd : |δ| ≤ 2 * s * R₀ ^ 2 * ‖x‖⁻¹ := by
        have hgeom := norm_sub_norm_sub_inner_unitDir_le hz (by linarith : 2 * R₀ ≤ ‖x - z‖)
          (sub_ne_zero.mp (norm_pos_iff.mp hxz_pos))
        have hinv_xz : R₀ ^ 2 / ‖x - z‖ ≤ 2 * R₀ ^ 2 * ‖x‖⁻¹ := by
          rw [div_eq_mul_inv]
          have : ‖x - z‖⁻¹ ≤ (‖x‖ / 2)⁻¹ := inv_anti₀ (half_pos hnx) hxz_lb
          rw [inv_div] at this
          calc R₀ ^ 2 * ‖x - z‖⁻¹ ≤ R₀ ^ 2 * (2 / ‖x‖) :=
                mul_le_mul_of_nonneg_left this (sq_nonneg R₀)
            _ = 2 * R₀ ^ 2 * ‖x‖⁻¹ := by ring
        dsimp [δ]; rw [abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left (hgeom.trans hinv_xz) hs.le).trans_eq (by ring)
      have hexp_δ := abs_exp_sub_one_le (by positivity : 0 ≤ 2 * s * R₀ ^ 2)
        (hδ_bd.trans (mul_le_of_le_one_right (by positivity)
          (inv_le_one_of_one_le₀ (by linarith : 1 ≤ ‖x‖))))
      have hexp_split : Real.exp (-s * ‖x - z‖) - Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ) =
          Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ) * (Real.exp δ - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add,
          show -s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ + δ = -s * ‖x - z‖ by dsimp [δ]; ring]
      have hin_le : Real.exp (s * ⟪unitDir x, z⟫_ℝ) ≤ Real.exp (s * R₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
          (by rw [norm_unitDir hx0, one_mul]; exact hz)) hs.le)
      have hrpow_inv : ‖x‖ ^ p * ‖x‖⁻¹ = ‖x‖ ^ (p - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hnx, sub_eq_add_neg]
      rw [← mul_sub, hexp_split, Real.exp_add (-s * ‖x‖),
        show A₀ * ‖x‖ ^ p * (Real.exp (-s * ‖x‖) * Real.exp (s * ⟪unitDir x, z⟫_ℝ) *
          (Real.exp δ - 1)) = (A₀ * ‖x‖ ^ p) *
          (Real.exp (-s * ‖x‖) * Real.exp (s * ⟪unitDir x, z⟫_ℝ) * (Real.exp δ - 1)) by ring,
        abs_mul, abs_of_pos (mul_pos hA₀ (Real.rpow_pos_of_pos hnx p)),
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc A₀ * ‖x‖ ^ p *
            (Real.exp (-s * ‖x‖) * Real.exp (s * ⟪unitDir x, z⟫_ℝ) * |Real.exp δ - 1|)
          ≤ A₀ * ‖x‖ ^ p * (Real.exp (-s * ‖x‖) * Real.exp (s * R₀) *
              (Real.exp (2 * s * R₀ ^ 2) * (2 * s * R₀ ^ 2 * ‖x‖⁻¹))) := by
            gcongr; exact hexp_δ.trans (mul_le_mul_of_nonneg_left hδ_bd (Real.exp_pos _).le)
        _ = C₃ * (‖x‖ ^ p * ‖x‖⁻¹) * Real.exp (-s * ‖x‖) := by dsimp [C₃]; ring
        _ = C₃ * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by rw [hrpow_inv]
    have htri : |helmholtzKernel mu (x - z) -
          A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ)| ≤
        (C₁ + C₂ + C₃) * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by
      set U₀ := helmholtzKernel mu (x - z)
      set U₁ := A₀ * ‖x - z‖ ^ p * Real.exp (-s * ‖x - z‖)
      set U₂ := A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x - z‖)
      set U₃ := A₀ * ‖x‖ ^ p * Real.exp (-s * ‖x‖ + s * ⟪unitDir x, z⟫_ℝ)
      calc |U₀ - U₃| = |(U₀ - U₁) + (U₁ - U₂) + (U₂ - U₃)| := by congr 1; abel
        _ ≤ |U₀ - U₁| + |U₁ - U₂| + |U₂ - U₃| :=
            (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ (C₁ + C₂ + C₃) * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by
            have := add_le_add (add_le_add hT1 hT2) hT3; linarith
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul htri (hM z) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_bd := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E))
    (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := R₀)) hpt
  rw [Real.norm_eq_abs] at hint_bd
  have hcoef : (C₁ + C₂ + C₃) * M * V₀ ≤ C_tot := by
    have hV₀ : 0 ≤ V₀ := measureReal_nonneg
    have hsum_nn : 0 ≤ C₁ + C₂ + C₃ := by positivity
    dsimp [C_tot]; nlinarith
  refine hint_bd.trans ?_
  calc (C₁ + C₂ + C₃) * M * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) * V₀
      = ((C₁ + C₂ + C₃) * M * V₀) * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by ring
    _ ≤ C_tot * ‖x‖ ^ (p - 1) * Real.exp (-s * ‖x‖) := by gcongr

/-- Uniform strict positivity of the directional far-field amplitude `helmholtzFarField mu g` on the
unit sphere when `(K_μ ⋆ g)(x) > 0` for all `‖x‖ = R` (`0 ≤ R₀ < R`). -/
theorem exists_le_helmholtzFarField [NeZero d] {mu M R₀ R : ℝ}
    (hmu : 0 < mu) (hR₀ : 0 ≤ R₀) (hRR₀ : R₀ < R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R₀ < ‖z‖ → g z = 0)
    (hpos : ∀ x, ‖x‖ = R → 0 < helmholtzConv mu g x) :
    ∃ c_min > 0, ∀ dir : EuclideanSpace ℝ (Fin d), ‖dir‖ = 1 →
      c_min ≤ helmholtzFarField mu g dir := by
  have hR : 0 < R := hR₀.trans_lt hRR₀
  obtain ⟨c₀, hc₀, hlow_conv⟩ :=
    exists_helmholtzKernel_mul_le_helmholtzConv hmu hR₀ hRR₀ hg hM hsupp hpos
  obtain ⟨c_K, hc_K, R₁, hR₁, hlow_K⟩ := exists_le_helmholtzKernel_of_norm_ge (d := d) hmu hR
  obtain ⟨X₀, hX₀, C_as, hC_as, hasymp⟩ :=
    helmholtzConv_asymptotic_atInfty hmu hR₀ hg hM hsupp
  set s := Real.sqrt (2 * mu)
  set p := (1 - (d : ℝ)) / 2
  set L := max X₀ (max R₁ (2 * C_as / (c₀ * c_K) + 1))
  have hL_pos : 0 < L := (by linarith : 0 < R₀ + 1).trans_le (hX₀.trans (le_max_left _ _))
  refine ⟨c₀ * c_K / 2, by positivity, fun dir hdir ↦ ?_⟩
  set x := L • dir
  have hx_norm : ‖x‖ = L := by rw [norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_of_pos hL_pos]
  have hunit_x : unitDir x = dir := by
    have hsmul : L • unitDir x = L • dir := by
      simpa [hx_norm, x] using norm_smul_unitDir x
    calc unitDir x = L⁻¹ • (L • unitDir x) := (inv_smul_smul₀ hL_pos.ne' _).symm
      _ = L⁻¹ • (L • dir) := by rw [hsmul]
      _ = dir := inv_smul_smul₀ hL_pos.ne' _
  have hL_R₁ : R₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hconv_lb : c₀ * c_K * L ^ p * Real.exp (-s * L) ≤ helmholtzConv mu g x := by
    have h1 := hlow_conv x (hR₁.trans (hx_norm ▸ hL_R₁))
    have h2 := mul_le_mul_of_nonneg_left (hlow_K x (hx_norm ▸ hL_R₁)) hc₀.le
    rw [hx_norm] at h2; linarith
  have has_ub := (abs_le.mp (hasymp x (hx_norm ▸ le_max_left _ _))).2
  rw [hunit_x, hx_norm, show L ^ (p - 1) = L ^ p * L⁻¹ by
    rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_neg_one]] at has_ub
  have hdiv : c₀ * c_K - C_as * L⁻¹ ≤ helmholtzFarField mu g dir := by
    have hcomb : (c₀ * c_K - C_as * L⁻¹) * (L ^ p * Real.exp (-s * L)) ≤
        helmholtzFarField mu g dir * (L ^ p * Real.exp (-s * L)) := by linarith
    exact le_of_mul_le_mul_right hcomb
      (mul_pos (Real.rpow_pos_of_pos hL_pos p) (Real.exp_pos _))
  have hCL : C_as * L⁻¹ ≤ c₀ * c_K / 2 := by
    have hL_ge : 2 * C_as / (c₀ * c_K) ≤ L := by
      have h1 : 2 * C_as / (c₀ * c_K) + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    rw [div_le_iff₀ (mul_pos hc₀ hc_K)] at hL_ge
    rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]; linarith
  linarith

end FarFieldAsymptotics

end Papers.arxiv_2106_13307
