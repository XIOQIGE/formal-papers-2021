module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.Zonoid.CosineTransform

import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2105_13171.EEKernels

/-!
# Planar Origin-Symmetric Convex Bodies Are Zonoids

This module proves the 2-dimensional remark in Section 3.1 of Siddharth Gavhale and Karel
Svadlenka, *Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`): every centrally symmetric convex body in `ℝ²` is a zonoid
(`isZonoid_of_isOriginSymmetric_fin_two`).

Proof: convolve the `π`-periodic support function `h(θ) = Z.innerSupportFun (cos θ, sin θ)` with a
`C^∞` periodic nonnegative mollifier `ρ_δ`, check convexity of the 1-homogeneous extension along
tangent lines to get `h_δ''(θ) + h_δ(θ) ≥ 0`, apply `eeInvCosine2D_cosine_transform` to write
`H_δ` as the support function of a `ConvexBody.randomZonoid`, and pass to the Hausdorff limit as
`δ → 0⁺` via `ConvexBody.isClosed_setOf_isZonoid`.

## Main declarations

- `Papers.«arxiv-2105.13171».isZonoid_of_isOriginSymmetric_fin_two`

## Source correspondence

- Section 3.1 (2D centrally symmetric convex bodies are zonoids) of `arXiv:2105.13171`.

## Formalization notes

- None (`README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

private noncomputable def planarRot (α : ℝ) (u : Euc[2]) : Euc[2] :=
  WithLp.toLp 2 ![Real.cos α * u 0 - Real.sin α * u 1, Real.sin α * u 0 + Real.cos α * u 1]

private lemma planarRot_neg_unit (α θ : ℝ) :
    planarRot (-α) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      WithLp.toLp 2 ![Real.cos (θ - α), Real.sin (θ - α)] := by
  ext i
  fin_cases i
  · simp [planarRot, Real.cos_sub]; ring
  · simp [planarRot, Real.sin_sub]; ring

private lemma planarRot_add (α : ℝ) (u v : Euc[2]) :
    planarRot α (u + v) = planarRot α u + planarRot α v := by
  ext i
  fin_cases i <;> simp [planarRot] <;> ring

private lemma planarRot_smul (α c : ℝ) (u : Euc[2]) :
    planarRot α (c • u) = c • planarRot α u := by
  ext i
  fin_cases i <;> simp [planarRot] <;> ring

private noncomputable def smoothPeriodicBump (δ α : ℝ) : ℝ :=
  Real.smoothTransition (1 - (Real.sin (α / 2) / δ) ^ 2)

private lemma contDiff_smoothPeriodicBump {δ : ℝ} :
    ContDiff ℝ ∞ (smoothPeriodicBump δ) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (((Real.contDiff_sin.comp (contDiff_id.div_const 2)).div_const δ).pow 2))

private lemma periodic_smoothPeriodicBump (δ : ℝ) :
    Function.Periodic (smoothPeriodicBump δ) (2 * Real.pi) := fun α ↦ by
  simp only [smoothPeriodicBump, add_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.sin_add_pi, neg_div, neg_sq]

private lemma smoothPeriodicBump_nonneg (δ α : ℝ) : 0 ≤ smoothPeriodicBump δ α :=
  Real.smoothTransition.nonneg _

private lemma smoothPeriodicBump_zero_of_abs_ge {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi)
    {α : ℝ} (hα1 : -Real.pi ≤ α) (hα2 : α ≤ Real.pi) (habs : ε ≤ |α|) :
    smoothPeriodicBump (Real.sin (ε / 2)) α = 0 := by
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hle : Real.sin (ε / 2) ≤ |Real.sin (α / 2)| := by
    have hmem1 : ε / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hmem2 : |α| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have habs_pi : |α| ≤ Real.pi := abs_le.mpr ⟨hα1, hα2⟩
      exact ⟨by linarith [abs_nonneg α, Real.pi_pos], by linarith⟩
    have hmono := Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 (by linarith)
    rcases le_total 0 α with h0 | h0
    · rw [abs_of_nonneg h0] at hmono
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · rw [abs_of_nonpos h0] at hmono
      have hneg : -α / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi hneg.1 hneg.2
        rwa [neg_div, Real.sin_neg, neg_nonneg] at this)]
      simpa [neg_div, Real.sin_neg] using hmono
  have hsq : 1 ≤ (Real.sin (α / 2) / Real.sin (ε / 2)) ^ 2 := by
    rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos hsin_pos, one_le_div hsin_pos]
    exact hle
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma smoothPeriodicBump_integral_pos (δ : ℝ) :
    0 < ∫ α in (-Real.pi)..Real.pi, smoothPeriodicBump δ α := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcont : Continuous (smoothPeriodicBump δ) :=
    (contDiff_smoothPeriodicBump (δ := δ)).continuous
  have h0 : smoothPeriodicBump δ 0 = 1 := by simp [smoothPeriodicBump]
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  let a := min r (Real.pi / 2) / 2
  have ha_pos : 0 < a := by positivity
  have ha_r : a < r := (half_lt_self (lt_min hr_pos (by positivity))).trans_le (min_le_left _ _)
  have ha_pi : a ≤ Real.pi / 2 := (half_le_self (by positivity)).trans (min_le_right _ _)
  have hint_full : IntegrableOn (smoothPeriodicBump δ) (Set.Ioc (-Real.pi) Real.pi) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsub : Set.Icc (-a) a ⊆ Set.Ioc (-Real.pi) Real.pi := fun x hx ↦
    ⟨by linarith [hx.1, ha_pi, Real.pi_pos], by linarith [hx.2, ha_pi, Real.pi_pos]⟩
  have hlow : ∀ x ∈ Set.Icc (-a) a, (1 / 2 : ℝ) ≤ smoothPeriodicBump δ x := fun x hx ↦ by
    have hdist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1, ha_r], by linarith [hx.2, ha_r]⟩
    have h1 := hr hdist
    rw [h0, Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc (-a) a) :=
    integrableOn_const (hs := by simp)
  have h1 := setIntegral_mono_on hconst_int (hint_full.mono_set hsub) measurableSet_Icc hlow
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h1
  have h2 := setIntegral_mono_set hint_full
    (Filter.Eventually.of_forall (smoothPeriodicBump_nonneg δ))
    (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  linarith

private lemma convexOn_secondDeriv_nonneg {f f' : ℝ → ℝ} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' L 0) : 0 ≤ L := by
  have hlim : Filter.Tendsto (fun s : ℝ ↦ (f' s - f' (-s)) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * L)) := by
    have h2 : Filter.Tendsto (fun s : ℝ ↦ (f' (-s) - f' 0) / (-s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_neg.tendsto' 0 0 (by simp) |>.mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
      exact (hf'.tendsto_slope_zero.comp hneg).congr fun s ↦ by
        simp only [Function.comp_apply, zero_add, smul_eq_mul, div_eq_mul_inv]
        ring
    have h1' : Filter.Tendsto (fun s : ℝ ↦ (f' s - f' 0) / s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_mono 0 fun s hs ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [Set.mem_Ioi.mp hs]
      exact (hf'.tendsto_slope_zero.mono_left hsub).congr fun s ↦ by
        simp only [zero_add, smul_eq_mul, div_eq_mul_inv]
        ring
    have hadd := h1'.add h2
    rw [show L + L = 2 * L by ring] at hadd
    exact hadd.congr fun s ↦ by ring
  have hfreq : ∀ t > 0, ∃ c ∈ Set.Ioo 0 t, 0 ≤ (f' c - f' (-c)) / c := by
    intro t ht
    let g : ℝ → ℝ := fun x ↦ f x + f (-x) - 2 * f 0
    have hg_diff : ∀ x, HasDerivAt g (f' x - f' (-x)) x := fun x ↦ by
      have hneg : HasDerivAt (fun y : ℝ ↦ f (-y)) (-f' (-x)) x :=
        ((hf (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      exact (((hf x).add hneg).sub_const (2 * f 0)).congr_deriv (by ring)
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      fun x _ ↦ (hg_diff x).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ f' x - f' (-x)) ht
      hg_cont (fun x _ ↦ hg_diff x)
    refine ⟨c, hc_mem, ?_⟩
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hgt_nonneg : 0 ≤ g t := by
      have hc := hconv.2 (Set.mem_univ t) (Set.mem_univ (-t))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      have h0 : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (-t) = 0 := by ring
      rw [h0] at hc
      dsimp [g]
      linarith
    have hsl : 0 ≤ f' c - f' (-c) := by
      rw [hc_eq, hg0, sub_zero]
      exact div_nonneg hgt_nonneg (sub_pos.mpr ht).le
    exact div_nonneg hsl hc_mem.1.le
  have hnonneg : 0 ≤ 2 * L := by
    by_contra hlt
    push Not at hlt
    have hmem : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (f' s - f' (-s)) / s < 0 :=
      hlim (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hmem
    obtain ⟨c, hc_mem, hc_nonneg⟩ := hfreq δ hδ_pos
    have hbad : (f' c - f' (-c)) / c < 0 := hδ_sub
      (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact hc_mem.2))
      hc_mem.1
    linarith
  linarith

private lemma isZonoid_of_isOriginSymmetric_fin_two_approx {Z : ConvexBody (Euc[2])}
    (hZ : Z.IsOriginSymmetric) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi) :
    ∃ P : ConvexBody (Euc[2]), P.IsZonoid ∧
      ∀ u : Euc[2], ‖u‖ ≤ 1 → |P.innerSupportFun u - Z.innerSupportFun u| ≤
        (∫ α in (-Real.pi)..Real.pi,
          (smoothPeriodicBump (Real.sin (ε / 2)) α /
            ∫ t in (-Real.pi)..Real.pi, smoothPeriodicBump (Real.sin (ε / 2)) t) *
          (‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖)) := by
  let δ : ℝ := Real.sin (ε / 2)
  have hδ : 0 < δ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  let Zint : ℝ := ∫ t in (-Real.pi)..Real.pi, smoothPeriodicBump δ t
  have hZint_pos : 0 < Zint := smoothPeriodicBump_integral_pos δ
  let ρ : ℝ → ℝ := fun α ↦ smoothPeriodicBump δ α / Zint
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_smoothPeriodicBump.div_const Zint
  have hρ_per : Function.Periodic ρ (2 * Real.pi) := fun α ↦ by
    simp only [ρ, periodic_smoothPeriodicBump δ α]
  have hρ_nn : ∀ α, 0 ≤ ρ α := fun α ↦ div_nonneg (smoothPeriodicBump_nonneg δ α) hZint_pos.le
  have hρ_int : ∫ α in (-Real.pi)..Real.pi, ρ α = 1 := by
    simp only [ρ, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    exact mul_inv_cancel₀ hZint_pos.ne'
  let H : Euc[2] → ℝ := fun u ↦
    ∫ α in (-Real.pi)..Real.pi, ρ α * Z.innerSupportFun (planarRot (-α) u)
  let h : ℝ → ℝ := fun θ ↦ H (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
  let hZ0 : ℝ → ℝ := fun θ ↦ Z.innerSupportFun (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
  have hZ_cont : Continuous Z.innerSupportFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨sSup ((‖·‖) '' (Z : Set (Euc[2]))),
      Z.sSup_norm_image_nonneg⟩) fun u v ↦ by
      rw [Real.dist_eq, Z.innerSupportFun_eq_supportFun_toDual,
        Z.innerSupportFun_eq_supportFun_toDual, dist_eq_norm]
      exact (Z.abs_supportFun_sub_le _ _).trans_eq
        (by rw [← map_sub, LinearIsometryEquiv.norm_map]; rfl)).continuous
  have hhZ0_cont : Continuous hZ0 :=
    hZ_cont.comp (by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i; fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hZ_neg : ∀ u : Euc[2], Z.innerSupportFun (-u) = Z.innerSupportFun u := fun u ↦ by
    rw [Z.innerSupportFun_def, Z.innerSupportFun_def]
    congr 1 with r
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hZ.neg_mem hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hZ.neg_mem hx, by simp⟩
  have hhZ0_per_pi : Function.Periodic hZ0 Real.pi := fun θ ↦ by
    dsimp [hZ0]
    have hvec : WithLp.toLp 2 ![Real.cos (θ + Real.pi), Real.sin (θ + Real.pi)] =
        -(WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by
      ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
    rw [hvec, hZ_neg]
  have hhZ0_per : Function.Periodic hZ0 (2 * Real.pi) := by
    simpa [two_mul] using hhZ0_per_pi.nat_mul 2
  have hh_eq_conv : ∀ θ, h θ = ∫ φ in (-Real.pi)..Real.pi, ρ (θ - φ) * hZ0 φ := fun θ ↦ by
    dsimp [h, H]
    have h1 : (fun α : ℝ ↦ ρ α * Z.innerSupportFun
        (planarRot (-α) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))) =
        fun α ↦ ρ α * hZ0 (θ - α) := by
      ext α; rw [planarRot_neg_unit]
    rw [h1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun φ ↦ ρ (θ - φ) * hZ0 φ) θ (a := -Real.pi) (b := Real.pi)
    simp_rw [sub_sub_cancel] at hsub
    rw [hsub]
    have hper_fn : Function.Periodic (fun φ ↦ ρ (θ - φ) * hZ0 φ) (2 * Real.pi) := fun φ ↦ by
      dsimp only
      have harg : θ - (φ + 2 * Real.pi) = (θ - φ) + (-1 : ℤ) • (2 * Real.pi) := by
        simp; ring
      rw [harg, hρ_per.zsmul, hhZ0_per φ]
    have hp := hper_fn.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
    rw [show θ - Real.pi + 2 * Real.pi = θ - -Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
    exact hp
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let ρ' : ℝ → ℝ := deriv ρ
  let ρ'' : ℝ → ℝ := deriv ρ'
  have hρ'_cd : ContDiff ℝ ∞ ρ' := (contDiff_infty_iff_deriv.mp hρ_cd).2
  have hρ''_cd : ContDiff ℝ ∞ ρ'' := (contDiff_infty_iff_deriv.mp hρ'_cd).2
  have hρ_diff1 : Differentiable ℝ ρ := hρ_cd.differentiable (by simp)
  have hρ_diff2 : Differentiable ℝ ρ' := hρ'_cd.differentiable (by simp)
  have hρ''_cont : Continuous ρ'' := hρ''_cd.continuous
  have hρ'_per : Function.Periodic ρ' (2 * Real.pi) := fun x ↦ by
    have hfn : (fun t ↦ ρ (t + 2 * Real.pi)) = ρ := funext fun t ↦ hρ_per t
    simpa only [ρ', deriv_comp_add_const] using congrArg (fun f : ℝ → ℝ ↦ deriv f x) hfn
  have hρ''_per : Function.Periodic ρ'' (2 * Real.pi) := fun x ↦ by
    have hfn : (fun t ↦ ρ' (t + 2 * Real.pi)) = ρ' := funext fun t ↦ hρ'_per t
    simpa only [ρ'', deriv_comp_add_const] using congrArg (fun f : ℝ → ℝ ↦ deriv f x) hfn
  have hh_deriv1 : ∀ θ, HasDerivAt h (∫ φ in (-Real.pi)..Real.pi, ρ' (θ - φ) * hZ0 φ) θ := by
    intro θ
    have hle_eq : ∀ s, h s = ∫ φ in Set.Ioc (-Real.pi) Real.pi, ρ (s - φ) * hZ0 φ := fun s ↦ by
      rw [hh_eq_conv s, intervalIntegral.integral_of_le hpi_le]
    rw [show h = fun s ↦ ∫ φ in Set.Ioc (-Real.pi) Real.pi, ρ (s - φ) * hZ0 φ from
        funext hle_eq,
      intervalIntegral.integral_of_le hpi_le]
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hhZ0_cont.continuousOn
    obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hρ'_cd.continuous.continuousOn
    have hd_all : ∀ s φ, HasDerivAt (fun t ↦ ρ (t - φ) * hZ0 φ) (ρ' (s - φ) * hZ0 φ) s :=
      fun s φ ↦ (((hρ_diff1 (s - φ)).hasDerivAt.comp s
        ((hasDerivAt_id s).sub_const φ)).congr_deriv (by simp [ρ'])).mul_const _
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
        (fun φ ↦ ρ (s - φ) * hZ0 φ) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun s ↦
      ((hρ_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).aestronglyMeasurable
    have hF_int : Integrable (fun φ ↦ ρ (θ - φ) * hZ0 φ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ((hρ_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF'_meas : AEStronglyMeasurable (fun φ ↦ ρ' (θ - φ) * hZ0 φ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ((hρ'_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).aestronglyMeasurable
    have hρ'_bd : ∀ x, ‖ρ' x‖ ≤ M1 := fun x ↦ by
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc hp x (-Real.pi)
      rw [← hρ'_per.zsmul k x]
      exact hM1 _ ⟨hk.1.le, by linarith [hk.2]⟩
    have hbound : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        ∀ s ∈ Set.univ, ‖ρ' (s - φ) * hZ0 φ‖ ≤ M1 * M0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ s _
      rw [norm_mul]
      exact mul_le_mul (hρ'_bd _) (hM0 φ ⟨hφ.1.le, hφ.2⟩) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hρ'_bd 0))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
      (integrableOn_const (hs := by simp))
      (Filter.Eventually.of_forall fun φ s _ ↦ hd_all s φ)).2
  have hh_deriv2 : ∀ θ, HasDerivAt (deriv h)
      (∫ φ in (-Real.pi)..Real.pi, ρ'' (θ - φ) * hZ0 φ) θ := by
    intro θ
    have h1_eq : deriv h = fun s ↦ ∫ φ in Set.Ioc (-Real.pi) Real.pi, ρ' (s - φ) * hZ0 φ := by
      ext s; rw [(hh_deriv1 s).deriv, intervalIntegral.integral_of_le hpi_le]
    rw [h1_eq, intervalIntegral.integral_of_le hpi_le]
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hhZ0_cont.continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hρ''_cont.continuousOn
    have hd_all : ∀ s φ, HasDerivAt (fun t ↦ ρ' (t - φ) * hZ0 φ) (ρ'' (s - φ) * hZ0 φ) s :=
      fun s φ ↦ (((hρ_diff2 (s - φ)).hasDerivAt.comp s
        ((hasDerivAt_id s).sub_const φ)).congr_deriv (by simp [ρ''])).mul_const _
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
        (fun φ ↦ ρ' (s - φ) * hZ0 φ) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun s ↦
      ((hρ'_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).aestronglyMeasurable
    have hF_int : Integrable (fun φ ↦ ρ' (θ - φ) * hZ0 φ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ((hρ'_cd.continuous.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF'_meas : AEStronglyMeasurable (fun φ ↦ ρ'' (θ - φ) * hZ0 φ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ((hρ''_cont.comp (continuous_const.sub continuous_id)).mul hhZ0_cont).aestronglyMeasurable
    have hρ''_bd : ∀ x, ‖ρ'' x‖ ≤ M2 := fun x ↦ by
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc hp x (-Real.pi)
      rw [← hρ''_per.zsmul k x]
      exact hM2 _ ⟨hk.1.le, by linarith [hk.2]⟩
    have hbound : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        ∀ s ∈ Set.univ, ‖ρ'' (s - φ) * hZ0 φ‖ ≤ M2 * M0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ s _
      rw [norm_mul]
      exact mul_le_mul (hρ''_bd _) (hM0 φ ⟨hφ.1.le, hφ.2⟩) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hρ''_bd 0))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
      (integrableOn_const (hs := by simp))
      (Filter.Eventually.of_forall fun φ s _ ↦ hd_all s φ)).2
  have hh_cont2 : Continuous (deriv (deriv h)) := by
    have h2_eq : deriv (deriv h) = fun θ ↦
        ∫ φ in Set.Ioc (-Real.pi) Real.pi, ρ'' (θ - φ) * hZ0 φ := by
      ext θ; rw [(hh_deriv2 θ).deriv, intervalIntegral.integral_of_le hpi_le]
    rw [h2_eq]
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hhZ0_cont.continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hρ''_cont.continuousOn
    have hρ''_bd : ∀ x, ‖ρ'' x‖ ≤ M2 := fun x ↦ by
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc hp x (-Real.pi)
      rw [← hρ''_per.zsmul k x]
      exact hM2 _ ⟨hk.1.le, by linarith [hk.2]⟩
    refine continuous_of_dominated
      (F := fun θ φ ↦ ρ'' (θ - φ) * hZ0 φ)
      (bound := fun _ ↦ M2 * M0) (fun θ ↦ ?_) ?_ (integrableOn_const (hs := by simp)) ?_
    · exact ((hρ''_cont.comp (continuous_const.sub continuous_id)).mul
        hhZ0_cont).aestronglyMeasurable
    · intro θ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      rw [norm_mul]
      exact mul_le_mul (hρ''_bd _) (hM0 φ ⟨hφ.1.le, hφ.2⟩) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hρ''_bd 0))
    · filter_upwards with φ
      exact (hρ''_cont.comp (continuous_id.sub continuous_const)).mul continuous_const
  have hh_cd2 : ContDiff ℝ 2 h := by
    have h1 : ContDiff ℝ 1 (deriv h) :=
      contDiff_one_iff_deriv.2 ⟨fun θ ↦ (hh_deriv2 θ).differentiableAt, hh_cont2⟩
    exact contDiff_succ_iff_deriv.2 ⟨fun θ ↦ (hh_deriv1 θ).differentiableAt, by simp, h1⟩
  have hh_per_pi : Function.Periodic h Real.pi := fun θ ↦ by
    dsimp [h, H]
    congr 1 with α
    have hvec : planarRot (-α) (WithLp.toLp 2 ![Real.cos (θ + Real.pi), Real.sin (θ + Real.pi)]) =
        -(planarRot (-α) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) := by
      rw [planarRot_neg_unit, planarRot_neg_unit]
      ext i; fin_cases i <;> simp [show θ + Real.pi - α = (θ - α) + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi]
    rw [hvec, hZ_neg]
  have hH_int : ∀ u : Euc[2], IntervalIntegrable
      (fun α ↦ ρ α * Z.innerSupportFun (planarRot (-α) u)) volume (-Real.pi) Real.pi := fun u ↦ by
    have hc : Continuous (fun α ↦ ρ α * Z.innerSupportFun (planarRot (-α) u)) := by
      refine hρ_cd.continuous.mul (hZ_cont.comp ?_)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact ((Real.continuous_cos.comp continuous_neg).mul continuous_const).sub
          ((Real.continuous_sin.comp continuous_neg).mul continuous_const)
      · exact ((Real.continuous_sin.comp continuous_neg).mul continuous_const).add
          ((Real.continuous_cos.comp continuous_neg).mul continuous_const)
    exact hc.intervalIntegrable _ _
  have hH_add_le : ∀ u v : Euc[2], H (u + v) ≤ H u + H v := fun u v ↦ by
    dsimp [H]
    rw [← intervalIntegral.integral_add (hH_int u) (hH_int v)]
    refine intervalIntegral.integral_mono_on hpi_le (hH_int (u + v))
      ((hH_int u).add (hH_int v)) fun α _ ↦ ?_
    rw [planarRot_add]
    calc ρ α * Z.innerSupportFun (planarRot (-α) u + planarRot (-α) v)
        ≤ ρ α * (Z.innerSupportFun (planarRot (-α) u) + Z.innerSupportFun (planarRot (-α) v)) :=
          mul_le_mul_of_nonneg_left (Z.innerSupportFun_add_le _ _) (hρ_nn α)
      _ = ρ α * Z.innerSupportFun (planarRot (-α) u) +
          ρ α * Z.innerSupportFun (planarRot (-α) v) := by ring
  have hH_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ u : Euc[2], H (c • u) = c * H u := fun {c} hc u ↦ by
    dsimp [H]
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with α
    rw [planarRot_smul, Z.innerSupportFun_smul_of_nonneg _ hc]
    ring
  have hH_conv : ConvexOn ℝ Set.univ H := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    calc H (a • u + b • v) ≤ H (a • u) + H (b • v) := hH_add_le _ _
      _ = a * H u + b * H v := by rw [hH_smul ha, hH_smul hb]⟩
  have hh_stiff_nn : ∀ θ : ℝ, 0 ≤ deriv (deriv h) θ + h θ := fun θ ↦ by
    let e0 : Euc[2] := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    let e1 : Euc[2] := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
    let f : ℝ → ℝ := fun t ↦ H (e0 + t • e1)
    have hf_conv : ConvexOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      have hlin : e0 + (a * t₁ + b * t₂) • e1 =
          a • (e0 + t₁ • e1) + b • (e0 + t₂ • e1) := by
        calc e0 + (a * t₁ + b * t₂) • e1
            = (a + b) • e0 + (a * t₁ + b * t₂) • e1 := by rw [hab, one_smul]
          _ = a • (e0 + t₁ • e1) + b • (e0 + t₂ • e1) := by module
      change H (e0 + (a * t₁ + b * t₂) • e1) ≤ a * H (e0 + t₁ • e1) + b * H (e0 + t₂ • e1)
      rw [hlin]
      exact hH_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hf_eq : ∀ t : ℝ, f t = Real.sqrt (1 + t ^ 2) * h (θ + Real.arctan t) := fun t ↦ by
      have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hvec : e0 + t • e1 = Real.sqrt (1 + t ^ 2) •
          WithLp.toLp 2 ![Real.cos (θ + Real.arctan t), Real.sin (θ + Real.arctan t)] := by
        ext i; fin_cases i
        · simp [e0, e1, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
          field_simp [hpos.ne']
          ring
        · simp [e0, e1, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
          field_simp [hpos.ne']
      dsimp [f, h]
      rw [hvec, hH_smul hpos.le]
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let ψ : ℝ → ℝ := fun t ↦ θ + Real.arctan t
    have hr_deriv : ∀ t, HasDerivAt r (t / r t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
        ((hasDerivAt_id t).pow 2).const_add 1 |>.congr_deriv (by dsimp; ring)
      exact (h1.sqrt (by positivity)).congr_deriv (by dsimp [r]; ring)
    have hψ_deriv : ∀ t, HasDerivAt ψ (1 + t ^ 2)⁻¹ t := fun t ↦
      (Real.hasDerivAt_arctan t).const_add θ |>.congr_deriv (one_div _)
    have hf'_all : ∀ t, HasDerivAt f
        ((t / r t) * h (ψ t) + r t * (deriv h (ψ t) * (1 + t ^ 2)⁻¹)) t := fun t ↦ by
      have hcomp : HasDerivAt (fun s ↦ h (ψ s)) (deriv h (ψ t) * (1 + t ^ 2)⁻¹) t :=
        ((hh_deriv1 (ψ t)).comp t (hψ_deriv t)).congr_deriv (by rw [(hh_deriv1 (ψ t)).deriv])
      exact ((hr_deriv t).mul hcomp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp [r, ψ]; exact hf_eq s)
    let f' : ℝ → ℝ := fun t ↦ (t / r t) * h (ψ t) + r t * (deriv h (ψ t) * (1 + t ^ 2)⁻¹)
    have hf''_0 : HasDerivAt f' (deriv (deriv h) θ + h θ) 0 := by
      have hr0 : r 0 = 1 := by simp [r]
      have hψ0 : ψ 0 = θ := by simp [ψ]
      have hq1 : HasDerivAt (fun t : ℝ ↦ t / r t) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).div (hr_deriv 0) (by simp [r])).congr_deriv (by simp [hr0])
      have hcomp0 : HasDerivAt (fun t : ℝ ↦ h (ψ t)) (deriv h θ * (1 + (0 : ℝ) ^ 2)⁻¹) 0 :=
        ((hh_deriv1 (ψ 0)).comp 0 (hψ_deriv 0)).congr_deriv
          (by rw [hψ0, (hh_deriv1 θ).deriv])
      have ht1 : HasDerivAt (fun t : ℝ ↦ (t / r t) * h (ψ t)) (h θ) 0 :=
        (hq1.mul hcomp0).congr_deriv (by simp [hr0, hψ0])
      have hinv0 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 0 := by
        have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 :=
          (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).congr_deriv (by norm_num)
        exact (hden.inv (by norm_num)).congr_deriv (by norm_num)
      have hdh : HasDerivAt (fun t : ℝ ↦ deriv h (ψ t)) (deriv (deriv h) θ) 0 :=
        ((hh_deriv2 (ψ 0)).comp 0 (hψ_deriv 0)).congr_deriv
          (by rw [hψ0, (hh_deriv2 θ).deriv]; norm_num)
      have ht2 : HasDerivAt (fun t : ℝ ↦ r t * (deriv h (ψ t) * (1 + t ^ 2)⁻¹))
          (deriv (deriv h) θ) 0 :=
        ((hr_deriv 0).mul (hdh.mul hinv0)).congr_deriv (by simp [hr0, hψ0])
      exact (ht1.add ht2).congr_deriv (by ring)
    exact convexOn_secondDeriv_nonneg hf_conv hf'_all hf''_0
  have hcos_inv : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), eeInvCosine2D h φ * |Real.cos (φ - θ)| = h θ :=
    eeInvCosine2D_cosine_transform hh_cd2 hh_per_pi
  have hee_nn : ∀ φ : ℝ, 0 ≤ eeInvCosine2D h φ := fun φ ↦ by
    rw [eeInvCosine2D_def]
    exact mul_nonneg (by positivity) (hh_stiff_nn (φ + Real.pi / 2))
  have hH_eq_int : ∀ u : Euc[2],
      H u = ∫ φ in Set.Ioc 0 (2 * Real.pi),
        |inner ℝ (eeInvCosine2D h φ • WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) u| := by
    intro u
    by_cases hu : u = 0
    · have hH0 : H 0 = 0 := by simpa using hH_smul (c := 0) le_rfl (0 : Euc[2])
      simp [hu, hH0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let w : Euc[2] := ‖u‖⁻¹ • u
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hw_norm
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      let z : ℂ := ⟨w 0, w 1⟩
      have hzn : ‖z‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        change Real.sqrt (w 0 ^ 2 + w 1 ^ 2) = 1
        rw [hw_sq, Real.sqrt_one]
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzn; norm_num at hzn
      have hw_eq : w = WithLp.toLp 2 ![Real.cos z.arg, Real.sin z.arg] := by
        ext i; fin_cases i
        · simp [Complex.cos_arg hz_ne, hzn, z]
        · simp [Complex.sin_arg, hzn, z]
      have hu_eq : u = ‖u‖ • WithLp.toLp 2 ![Real.cos z.arg, Real.sin z.arg] := by
        rw [← hw_eq, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [hu_eq, hH_smul hu_pos.le]
      change ‖u‖ * h z.arg = _
      rw [← hcos_inv z.arg, intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
      congr 1 with φ
      have hinner : inner ℝ (WithLp.toLp 2 ![Real.cos φ, Real.sin φ])
          (WithLp.toLp 2 ![Real.cos z.arg, Real.sin z.arg]) = Real.cos (φ - z.arg) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [Real.cos_sub]
        ring
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (hee_nn φ), abs_of_nonneg hu_pos.le, hinner]
      ring
  let V : ℝ → Euc[2] := fun φ ↦ eeInvCosine2D h φ • WithLp.toLp 2 ![Real.cos φ, Real.sin φ]
  have hV_cont : Continuous V := by
    have hee_cont : Continuous (eeInvCosine2D h) :=
      continuous_const.mul ((hh_cont2.comp (continuous_id.add continuous_const)).add
        (hh_cd2.continuous.comp (continuous_id.add continuous_const)))
    refine hee_cont.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_)
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  have hV_int : Integrable V (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hV_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let P : ConvexBody (Euc[2]) := ConvexBody.randomZonoid V hV_int
  refine ⟨P, ConvexBody.isZonoid_randomZonoid V hV_int, fun u hu ↦ ?_⟩
  rw [ConvexBody.innerSupportFun_randomZonoid V hV_int u, ← hH_eq_int u]
  dsimp [H]
  have hZ_eq : Z.innerSupportFun u = ∫ α in (-Real.pi)..Real.pi, ρ α * Z.innerSupportFun u := by
    rw [intervalIntegral.integral_mul_const, hρ_int, one_mul]
  calc |H u - Z.innerSupportFun u|
      = |∫ α in (-Real.pi)..Real.pi,
          ρ α * (Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u)| := by
        dsimp [H]
        conv_lhs => rw [hZ_eq]
        rw [← intervalIntegral.integral_sub (hH_int u)
          ((hρ_cd.continuous.mul_const _).intervalIntegrable _ _)]
        refine congrArg abs (intervalIntegral.integral_congr fun α _ ↦ by ring)
    _ ≤ ∫ α in (-Real.pi)..Real.pi,
          ‖ρ α * (Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u)‖ := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm hpi_le
    _ = ∫ α in (-Real.pi)..Real.pi,
          ρ α * ‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖ := by
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hρ_nn α)]

/-- **2D Central-Symmetry Zonoid Theorem** (`Section 3.1`, `arXiv:2105.13171`):
In dimension 2 (`EuclideanSpace ℝ (Fin 2)`), every origin-symmetric convex body is a zonoid. -/
theorem isZonoid_of_isOriginSymmetric_fin_two {Z : ConvexBody (Euc[2])}
    (hZ : Z.IsOriginSymmetric) : Z.IsZonoid := by
  rw [ConvexBody.isZonoid_iff, Metric.mem_closure_iff]
  intro η hη
  let C : ℝ≥0 := ⟨sSup ((‖·‖) '' (Z : Set (Euc[2]))), Z.sSup_norm_image_nonneg⟩
  have hLip : ∀ u v : Euc[2], |Z.innerSupportFun u - Z.innerSupportFun v| ≤ (C : ℝ) * ‖u - v‖ :=
    fun u v ↦ by
      rw [Z.innerSupportFun_eq_supportFun_toDual, Z.innerSupportFun_eq_supportFun_toDual]
      exact (Z.abs_supportFun_sub_le _ _).trans_eq
        (by rw [← map_sub, LinearIsometryEquiv.norm_map]; rfl)
  have hrot_bound : ∀ α (u : Euc[2]), ‖u‖ ≤ 1 → ‖planarRot (-α) u - u‖ ≤ 2 * |α| := by
    intro α u hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hnorm_sq : ‖planarRot (-α) u - u‖ ^ 2 ≤ (2 * |α|) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      have hsq_eq : ‖(planarRot (-α) u - u) 0‖ ^ 2 + ‖(planarRot (-α) u - u) 1‖ ^ 2 =
          ((Real.cos (-α) - 1) ^ 2 + (Real.sin (-α)) ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
        simp [planarRot, Real.norm_eq_abs, sq_abs]; ring
      rw [hsq_eq]
      have hcoef : (Real.cos (-α) - 1) ^ 2 + (Real.sin (-α)) ^ 2 ≤ (2 * |α|) ^ 2 := by
        have hid : (Real.cos (-α) - 1) ^ 2 + (Real.sin (-α)) ^ 2 =
            4 * (Real.sin (α / 2)) ^ 2 := by
          have h1s := Real.sin_sq_add_cos_sq (-α)
          have hcs := Real.cos_sq_add_sin_sq (α / 2)
          have h2c : Real.cos (-α) = 1 - 2 * Real.sin (α / 2) ^ 2 := by
            conv_lhs => rw [Real.cos_neg, show α = 2 * (α / 2) by ring, Real.cos_two_mul]
            linarith
          linear_combination h1s - 2 * h2c
        rw [hid]
        have hsin : |Real.sin (α / 2)| ≤ |α| / 2 := by
          simpa [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            Real.abs_sin_sub_sin_le (α / 2) 0
        have hsq' : (Real.sin (α / 2)) ^ 2 ≤ (|α| / 2) ^ 2 := by
          have hle_abs : |Real.sin (α / 2)| ≤ |(|α| / 2)| := by
            rw [abs_of_nonneg (div_nonneg (abs_nonneg α) (by norm_num))]
            exact hsin
          exact sq_le_sq.mpr hle_abs
        calc 4 * (Real.sin (α / 2)) ^ 2 ≤ 4 * (|α| / 2) ^ 2 := by gcongr
          _ = |α| ^ 2 := by ring
          _ ≤ (2 * |α|) ^ 2 := by nlinarith [sq_nonneg |α|]
      calc ((Real.cos (-α) - 1) ^ 2 + (Real.sin (-α)) ^ 2) * (u 0 ^ 2 + u 1 ^ 2)
          ≤ (2 * |α|) ^ 2 * 1 := mul_le_mul hcoef hu_sq (by positivity) (by positivity)
        _ = (2 * |α|) ^ 2 := mul_one _
    nlinarith [norm_nonneg (planarRot (-α) u - u), abs_nonneg α]
  let ε : ℝ := min Real.pi (η / (4 * ((C : ℝ) + 1)))
  have hε0 : 0 < ε := lt_min Real.pi_pos (div_pos hη (by positivity))
  have hεpi : ε ≤ Real.pi := min_le_left _ _
  obtain ⟨P, hP_zon, hP_dist⟩ := isZonoid_of_isOriginSymmetric_fin_two_approx hZ hε0 hεpi
  have hdist_P : dist Z P < η := by
    rw [dist_comm, ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    have hle : sSup ((fun f : StrongDual ℝ (Euc[2]) ↦ |P.supportFun f - Z.supportFun f|) ''
        Metric.closedBall 0 1) ≤ η / 2 := by
      refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      let u : Euc[2] := (InnerProductSpace.toDual ℝ (Euc[2])).symm f
      have hu : ‖u‖ ≤ 1 := by
        simpa [u, LinearIsometryEquiv.norm_map, dist_zero_right] using Metric.mem_closedBall.mp hf
      have h1 := Z.innerSupportFun_eq_supportFun_toDual u
      have h2 := P.innerSupportFun_eq_supportFun_toDual u
      simp only [u, LinearIsometryEquiv.apply_symm_apply] at h1 h2
      dsimp only
      rw [← h1, ← h2]
      refine (hP_dist u hu).trans ?_
      let δ : ℝ := Real.sin (ε / 2)
      let Zint : ℝ := ∫ t in (-Real.pi)..Real.pi, smoothPeriodicBump δ t
      have hZint_pos : 0 < Zint := smoothPeriodicBump_integral_pos δ
      let ρ : ℝ → ℝ := fun α ↦ smoothPeriodicBump δ α / Zint
      have hρ_nn : ∀ α, 0 ≤ ρ α := fun α ↦ div_nonneg (smoothPeriodicBump_nonneg δ α) hZint_pos.le
      have hρ_int : ∫ α in (-Real.pi)..Real.pi, ρ α = 1 := by
        simp only [ρ, div_eq_mul_inv, intervalIntegral.integral_mul_const]
        exact mul_inv_cancel₀ hZint_pos.ne'
      have hpt : ∀ α ∈ Set.Icc (-Real.pi) Real.pi,
          ρ α * ‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖ ≤
            ρ α * (η / 2) := fun α hα ↦ by
        by_cases habs : ε ≤ |α|
        · have hb : smoothPeriodicBump δ α = 0 :=
            smoothPeriodicBump_zero_of_abs_ge hε0 hεpi hα.1 hα.2 habs
          simp [ρ, hb]
        · push Not at habs
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn α)
          calc ‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖
              = |Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u| := Real.norm_eq_abs _
            _ ≤ (C : ℝ) * ‖planarRot (-α) u - u‖ := hLip _ _
            _ ≤ (C : ℝ) * (2 * |α|) := mul_le_mul_of_nonneg_left (hrot_bound α u hu) C.2
            _ ≤ (C : ℝ) * (2 * ε) := by gcongr
            _ ≤ ((C : ℝ) + 1) * (2 * (η / (4 * ((C : ℝ) + 1)))) := by
              have hle_ε : ε ≤ η / (4 * ((C : ℝ) + 1)) := min_le_right _ _
              have hC0 : (0 : ℝ) ≤ C := C.2
              nlinarith
            _ = η / 2 := by field_simp [(by positivity : (C : ℝ) + 1 ≠ 0)]; ring
      have hint_l : IntervalIntegrable
          (fun α ↦ ρ α * ‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖)
          volume (-Real.pi) Real.pi := by
        refine (((contDiff_smoothPeriodicBump (δ := δ)).continuous.div_const Zint).mul
          ?_).intervalIntegrable _ _
        refine Continuous.norm (Continuous.sub ?_ continuous_const)
        have hrot_cont : Continuous (fun α ↦ planarRot (-α) u) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
          rw [continuous_pi_iff]
          intro i; fin_cases i
          · exact ((Real.continuous_cos.comp continuous_neg).mul continuous_const).sub
              ((Real.continuous_sin.comp continuous_neg).mul continuous_const)
          · exact ((Real.continuous_sin.comp continuous_neg).mul continuous_const).add
              ((Real.continuous_cos.comp continuous_neg).mul continuous_const)
        exact Continuous.comp (by
          refine (LipschitzWith.of_dist_le_mul (K := C) fun a b ↦ ?_).continuous
          rw [Real.dist_eq, dist_eq_norm]
          exact hLip a b) hrot_cont
      have hint_r : IntervalIntegrable (fun α ↦ ρ α * (η / 2)) volume (-Real.pi) Real.pi :=
        (((contDiff_smoothPeriodicBump (δ := δ)).continuous.div_const Zint).mul_const
          _).intervalIntegrable _ _
      calc ∫ α in (-Real.pi)..Real.pi,
            ρ α * ‖Z.innerSupportFun (planarRot (-α) u) - Z.innerSupportFun u‖
          ≤ ∫ α in (-Real.pi)..Real.pi, ρ α * (η / 2) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_l hint_r hpt
        _ = η / 2 := by rw [intervalIntegral.integral_mul_const, hρ_int, one_mul]
    linarith
  rw [ConvexBody.isZonoid_iff] at hP_zon
  obtain ⟨Q, ⟨N, v, rfl⟩, hQP⟩ := Metric.mem_closure_iff.mp hP_zon ((η - dist Z P) / 2)
    (by linarith)
  refine ⟨ConvexBody.symmZonotope Finset.univ v, ⟨N, v, rfl⟩, ?_⟩
  rw [dist_comm] at hQP ⊢
  calc dist (ConvexBody.symmZonotope Finset.univ v) Z
      ≤ dist (ConvexBody.symmZonotope Finset.univ v) P + dist P Z := dist_triangle _ _ _
    _ < (η - dist Z P) / 2 + dist P Z := by gcongr
    _ = (η - dist Z P) / 2 + dist Z P := by rw [dist_comm P Z]
    _ < η := by linarith

end Papers.arxiv_2105_13171
