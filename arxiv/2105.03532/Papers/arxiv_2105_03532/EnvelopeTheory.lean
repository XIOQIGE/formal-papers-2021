/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, "Convex envelopes for ray-concave functions", arXiv:2105.03532 (v1),
   https://arxiv.org/abs/2105.03532, DOI: https://doi.org/10.1007/s11590-022-01852-2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03532.RegionCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Convex Envelopes for Ray-Concave Functions

Global convexity, main convex envelope characterization, positive homogeneity criteria, and the
positively homogeneous function corollary for `raySecant P f`:

* **Global convexity across regions (Lemma 3)**:
  `convexOn_raySecant_of_forall_convexOn_regions` (under `Module.finrank ℝ E ≠ 1 ∨ 0 ∉ interior P`)
  and the unconditional nonnegative-orthant specialization `convexOn_raySecant_of_subset_nonneg`.
* **Main convex envelope theorem (Theorem 1)**: `isConvexEnvelopeOn_raySecant`,
  `isConvexEnvelopeOn_raySecant_of_contDiffOn`, and `eqOn_convexEnvelopeOf_raySecant`.
* **Positive homogeneity criteria and homogeneous-function corollary (Section 3.3)**:
  `raySecant_rayEntry_eq`, `raySecant_rayExit_eq`,
  `isPositivelyHomogeneousOn_raySecant_iff_map_zero`, `raySecant_eq_inner_mul_rayExit_of_map_zero`,
  `isConvexEnvelopeOn_sub_const_iff`, `convexEnvelopeOf_eq_add_const_of_sub`,
  `isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem`,
  `isPositivelyHomogeneousOn_raySecant_iff_hyperplane_of_zero_notMem`,
  `raySecant_eq_self_of_isPositivelyHomogeneousOn`,
  `isRayConcaveOn_of_isPositivelyHomogeneousOn`,
  `convexOn_of_isPositivelyHomogeneousOn`, and `concaveOn_of_isPositivelyHomogeneousOn`.

## Main declarations

* `Papers.arxiv_2105_03532.convexOn_raySecant_of_forall_convexOn_regions`,
  `Papers.arxiv_2105_03532.convexOn_raySecant_of_subset_nonneg`
* `Papers.arxiv_2105_03532.isConvexEnvelopeOn_raySecant`,
  `Papers.arxiv_2105_03532.isConvexEnvelopeOn_raySecant_of_contDiffOn`,
  `Papers.arxiv_2105_03532.eqOn_convexEnvelopeOf_raySecant`
* `Papers.arxiv_2105_03532.raySecant_rayEntry_eq`,
  `Papers.arxiv_2105_03532.raySecant_rayExit_eq`,
  `Papers.arxiv_2105_03532.isPositivelyHomogeneousOn_raySecant_iff_map_zero`,
  `Papers.arxiv_2105_03532.raySecant_eq_inner_mul_rayExit_of_map_zero`,
  `Papers.arxiv_2105_03532.isConvexEnvelopeOn_sub_const_iff`,
  `Papers.arxiv_2105_03532.convexEnvelopeOf_eq_add_const_of_sub`,
  `Papers.arxiv_2105_03532.isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem`,
  `Papers.arxiv_2105_03532.isPositivelyHomogeneousOn_raySecant_iff_hyperplane_of_zero_notMem`,
  `Papers.arxiv_2105_03532.raySecant_eq_self_of_isPositivelyHomogeneousOn`,
  `Papers.arxiv_2105_03532.isRayConcaveOn_of_isPositivelyHomogeneousOn`,
  `Papers.arxiv_2105_03532.convexOn_of_isPositivelyHomogeneousOn`,
  `Papers.arxiv_2105_03532.concaveOn_of_isPositivelyHomogeneousOn`

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`), Sections 3 and 3.2–3.3:
* Section 3, Theorem 1 (`\label{thm:main}`, lines 187–195) and Remark 1 (`\label{remark:first}`,
  lines 196–198): `isConvexEnvelopeOn_raySecant`,
  `isConvexEnvelopeOn_raySecant_of_contDiffOn`, `eqOn_convexEnvelopeOf_raySecant`,
  `isConvexEnvelopeOn_sub_const_iff`.
* Section 3.2, Lemma 3 (lines 655–662, 782): `convexOn_raySecant_of_forall_convexOn_regions`,
  `convexOn_raySecant_of_subset_nonneg`.
* Section 3.3, Lemma 4 (lines 802–813), additive shift remark (line 815), Lemma 5 (lines 817–836),
  and Corollary 1 (`\label{cor:f_homogeneous}`, lines 839–846):
  `isPositivelyHomogeneousOn_raySecant_iff_map_zero`, `raySecant_eq_inner_mul_rayExit_of_map_zero`,
  `convexEnvelopeOf_eq_add_const_of_sub`,
  `isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem`,
  `isPositivelyHomogeneousOn_raySecant_iff_hyperplane_of_zero_notMem`,
  `convexOn_of_isPositivelyHomogeneousOn`, `concaveOn_of_isPositivelyHomogeneousOn`.

## Formalization notes

In `arXiv:2105.03532v1`, Theorem 1 (`\label{thm:main}`, which omits `P ⊆ ℝ^n_+`) fails as stated
in dimension `n = 1` when `0 ∈ interior P`
(`Papers.arxiv_2105_03532.theorem_main_dim_one_counterexample`), and extending Lemma 3
beyond `P ⊆ ℝ^n_+` (as invoked in Theorem 1's proof at line 787) likewise requires
`Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P`; when `P ⊆ ℝ^n_+`, Lemma 3 holds unconditionally
in every dimension (`convexOn_raySecant_of_subset_nonneg`). Meanwhile,
`isConvexEnvelopeOn_raySecant` assumes `ContinuousOn f P` and `ContDiffOn ℝ 1 f (P \ {0})` rather
than `ContDiffOn ℝ 1 f P`, so that it also applies to functions such as the reliability example
(`Papers.arxiv_2105_03532.example_prob_not_differentiable_at_zero`). Corollary 1
(`convexOn_of_isPositivelyHomogeneousOn` and `concaveOn_of_isPositivelyHomogeneousOn`) holds in
every dimension including `n = 1` under `ContDiffOn ℝ 1 f P`.
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

/-! ### 1. Lemma 3 and Theorem 1: Global Convexity and Convex Envelope -/

section Lemma3AndTheorem1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma le_chord_of_local_midpoint {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 1))
    (hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ η ∈ Ioo (0 : ℝ) ε,
      t - η ∈ Icc (0 : ℝ) 1 ∧ t + η ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ (φ (t - η) + φ (t + η)) / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
  let c : ℝ → ℝ := fun u ↦ φ u - ((1 - u) * φ 0 + u * φ 1)
  have hc : ContinuousOn c (Icc 0 1) :=
    hcont.sub (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  suffices ∀ u ∈ Icc (0 : ℝ) 1, c u ≤ 0 by linarith [this t ht]
  by_contra! ⟨u, hu, hcu⟩
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu⟩ hc
  rw [isMaxOn_iff] at hmax
  have hS_closed : IsClosed {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ c v ≤ c t} :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t₀, ⟨ht₀, ht₀v : c v ≤ c t₀⟩, hleast⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1).exists_isLeast ⟨v, hv, le_rfl⟩
  have hM : 0 < c v := hcu.trans_le (hmax _ hu)
  have ht₀_gt : 0 < t₀ := ht₀.1.lt_of_ne (by rintro rfl; simp [c] at ht₀v; linarith)
  have ht₀_lt : t₀ < 1 := ht₀.2.lt_of_ne (by rintro rfl; simp [c] at ht₀v; linarith)
  obtain ⟨ε, hε, hmid⟩ := hloc t₀ ⟨ht₀_gt, ht₀_lt⟩
  let η : ℝ := min (ε / 2) (min (t₀ / 2) ((1 - t₀) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hε) (lt_min (half_pos ht₀_gt) (half_pos (by linarith)))
  have hη_lt : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨hml, hmr, hφ_mid⟩ := hmid η ⟨hη_pos, hη_lt⟩
  have hlt_left : c (t₀ - η) < c v := lt_of_not_ge fun hge ↦ by linarith [hleast ⟨hml, hge⟩]
  have hle_right : c (t₀ + η) ≤ c v := hmax _ hmr
  have hc_mid : c t₀ ≤ (c (t₀ - η) + c (t₀ + η)) / 2 := by dsimp [c]; linarith
  linarith

private lemma convexOn_interior_raySecant_of_forall_convexOn_regions {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hdim : Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f)
    (hg_regions : ∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f)) :
    ConvexOn ℝ (interior P) (raySecant P f) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨hP.convex.interior, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [Subsingleton.elim y x, ← add_smul, hab, one_smul]
    simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
  have hseg_chord : ∀ x ∈ interior P, ∀ y ∈ interior P, (0 : E) ∉ segment ℝ x y →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        raySecant P f (a • x + b • y) ≤ a * raySecant P f x + b * raySecant P f y := by
    intro x hx y hy h0not a b ha hb hab
    by_cases hxy : x = y
    · subst hxy; rw [← add_smul, hab, one_smul]; simp only [← add_mul, hab, one_mul, le_rfl]
    let φ : ℝ → ℝ := fun t ↦ raySecant P f ((1 - t) • x + t • y)
    have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ interior P \ {0} := fun t ht ↦
      ⟨hP.convex.interior hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t),
       fun h0eq ↦ h0not ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, h0eq⟩⟩
    have hsec_cont : ContinuousOn (raySecant P f) P := continuousOn_raySecant hP hint hf_cont
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      hsec_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • x + t • y).continuousOn
        fun t ht ↦ interior_subset (hline_mem t ht).1
    have hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ η ∈ Ioo (0 : ℝ) ε,
        t - η ∈ Icc (0 : ℝ) 1 ∧ t + η ∈ Icc (0 : ℝ) 1 ∧
        φ t ≤ (φ (t - η) + φ (t + η)) / 2 := fun t ht ↦ by
      have hv_mem := hline_mem t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨ε₀, hε₀, -, hmid⟩ := local_midpoint_raySecant_of_regions (d := y - x)
        hP hint hf_cont hf_diff hf_ray hg_regions hv_mem.1 hv_mem.2
      let ε : ℝ := min ε₀ (min (t / 2) ((1 - t) / 2))
      have hε_pos : 0 < ε := lt_min hε₀ (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2)))
      refine ⟨ε, hε_pos, fun η hη ↦ ?_⟩
      have hη_le_t : η ≤ t / 2 := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hη_le_1t : η ≤ (1 - t) / 2 := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨⟨by linarith [hη_le_t, ht.1], by linarith [hη.1, ht.2]⟩,
        ⟨by linarith [hη.1, ht.1], by linarith [hη_le_1t, ht.2]⟩, ?_⟩
      have hminus : (1 - (t - η)) • x + (t - η) • y =
          ((1 - t) • x + t • y) - η • (y - x) := by module
      have hplus : (1 - (t + η)) • x + (t + η) • y =
          ((1 - t) • x + t • y) + η • (y - x) := by module
      dsimp only [φ]
      rw [hminus, hplus]
      exact hmid η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
    have hle := le_chord_of_local_midpoint hφ_cont hloc ⟨hb, by linarith⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    simpa [φ] using hle
  refine ⟨hP.convex.interior, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases h0seg : (0 : E) ∉ segment ℝ x y
  · exact hseg_chord x hx y hy h0seg a b ha hb hab
  push Not at h0seg
  rcases hdim with hne1 | h0not
  · by_cases hxy : x = y
    · subst hxy
      rw [← add_smul, hab, one_smul]
      simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({y - x} : Set E)) ≤ 1 :=
      (finrank_span_le_card ({y - x} : Set E)).trans (by simp)
    have hfin_lt : Module.finrank ℝ (Submodule.span ℝ ({y - x} : Set E)) <
        Module.finrank ℝ E := by
      have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
      omega
    have hne_top : Submodule.span ℝ ({y - x} : Set E) ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hfin_lt; omega
    obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ ({y - x} : Set E) := by
      by_contra hall; push Not at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨u₀, s₀, _, _, hus, hs₀⟩ := h0seg
    have hu₀ : u₀ = 1 - s₀ := by linarith
    rw [hu₀] at hs₀
    have hx_span : x ∈ Submodule.span ℝ ({y - x} : Set E) := by
      have hsum_zero : x + s₀ • (y - x) = 0 := by
        calc
          x + s₀ • (y - x) = (1 - s₀) • x + s₀ • y := by module
          _ = 0 := hs₀
      have hx_eq : x = (-s₀) • (y - x) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum_zero
      have hmem : (-s₀) • (y - x) ∈ Submodule.span ℝ ({y - x} : Set E) :=
        Submodule.smul_mem _ (-s₀) (Submodule.subset_span (mem_singleton (y - x)))
      rwa [← hx_eq] at hmem
    have hseg_span : ∀ p ∈ segment ℝ x y, p ∈ Submodule.span ℝ ({y - x} : Set E) := by
      rintro p ⟨u, v, _, _, huv, rfl⟩
      have hp_eq : u • x + v • y = x + v • (y - x) := by
        rw [show u = 1 - v by linarith]; module
      rw [hp_eq]
      exact Submodule.add_mem _ hx_span
        (Submodule.smul_mem _ v (Submodule.subset_span (mem_singleton (y - x))))
    have hev_x : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), x + δ • w ∈ interior P := by
      have hcont : Continuous (fun δ : ℝ ↦ x + δ • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using isOpen_interior.mem_nhds hx)
    have hev_y : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), y + δ • w ∈ interior P := by
      have hcont : Continuous (fun δ : ℝ ↦ y + δ • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using isOpen_interior.mem_nhds hy)
    have hev_ineq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        raySecant P f (a • (x + δ • w) + b • (y + δ • w)) ≤
          a * raySecant P f (x + δ • w) + b * raySecant P f (y + δ • w) := by
      filter_upwards [hev_x, hev_y, self_mem_nhdsWithin] with δ hδx hδy (hδpos : 0 < δ)
      refine hseg_chord (x + δ • w) hδx (y + δ • w) hδy ?_ a b ha hb hab
      rintro ⟨u, v, hu, hv, huv, h0eq⟩
      have hsplit : u • (x + δ • w) + v • (y + δ • w) =
          (u • x + v • y) + δ • w := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
      rw [hsplit] at h0eq
      have hw_eq : w = (-δ⁻¹) • (u • x + v • y) := by
        have hadd : δ • w = -(u • x + v • y) := eq_neg_of_add_eq_zero_right h0eq
        calc
          w = δ⁻¹ • (δ • w) := by rw [smul_smul, inv_mul_cancel₀ hδpos.ne', one_smul]
          _ = δ⁻¹ • (-(u • x + v • y)) := by rw [hadd]
          _ = (-δ⁻¹) • (u • x + v • y) := by rw [smul_neg, neg_smul]
      exact hw (hw_eq ▸ Submodule.smul_mem _ (-δ⁻¹)
        (hseg_span _ ⟨u, v, hu, hv, huv, rfl⟩))
    have hsec_cont := continuousOn_raySecant hP hint hf_cont
    have hxy_int : a • x + b • y ∈ interior P := hP.convex.interior hx hy ha hb hab
    have hlim_l : Tendsto (fun δ : ℝ ↦ raySecant P f (a • (x + δ • w) + b • (y + δ • w)))
        (𝓝[>] (0 : ℝ)) (𝓝 (raySecant P f (a • x + b • y))) := by
      have hcont_c : Continuous (fun δ : ℝ ↦ a • (x + δ • w) + b • (y + δ • w)) := by fun_prop
      have hca : ContinuousAt (raySecant P f) (a • x + b • y) :=
        hsec_cont.continuousAt (mem_interior_iff_mem_nhds.mp (interior_mono (fun _ h ↦ h) hxy_int))
      refine (hca.tendsto.comp ?_).mono_left nhdsWithin_le_nhds
      simpa [hab] using (hcont_c.continuousAt (x := (0 : ℝ))).tendsto
    have hlim_r : Tendsto
        (fun δ : ℝ ↦ a * raySecant P f (x + δ • w) + b * raySecant P f (y + δ • w))
        (𝓝[>] (0 : ℝ)) (𝓝 (a * raySecant P f x + b * raySecant P f y)) := by
      have hcax : ContinuousAt (raySecant P f) x :=
        hsec_cont.continuousAt (mem_interior_iff_mem_nhds.mp (interior_mono (fun _ h ↦ h) hx))
      have hcay : ContinuousAt (raySecant P f) y :=
        hsec_cont.continuousAt (mem_interior_iff_mem_nhds.mp (interior_mono (fun _ h ↦ h) hy))
      have hcont_x : Continuous fun δ : ℝ ↦ x + δ • w := by fun_prop
      have hcont_y : Continuous fun δ : ℝ ↦ y + δ • w := by fun_prop
      have htx : Tendsto (fun δ : ℝ ↦ raySecant P f (x + δ • w)) (𝓝[>] (0 : ℝ))
          (𝓝 (raySecant P f x)) :=
        (hcax.tendsto.comp (by simpa using (hcont_x.continuousAt (x := (0 : ℝ))).tendsto)).mono_left
          nhdsWithin_le_nhds
      have hty : Tendsto (fun δ : ℝ ↦ raySecant P f (y + δ • w)) (𝓝[>] (0 : ℝ))
          (𝓝 (raySecant P f y)) :=
        (hcay.tendsto.comp (by simpa using (hcont_y.continuousAt (x := (0 : ℝ))).tendsto)).mono_left
          nhdsWithin_le_nhds
      exact (tendsto_const_nhds.mul htx).add (tendsto_const_nhds.mul hty)
    simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hlim_l hlim_r hev_ineq
  · exact False.elim (h0not (hP.convex.interior.segment_subset hx hy h0seg))

/-- **Lemma 3**: If `raySecant P f` is convex over every full-dimensional region
`B ∈ fullDimRegions P`, and either `Module.finrank ℝ E ≠ 1` or `0 ∉ interior P`, then
`raySecant P f` is convex over `P`. -/
theorem convexOn_raySecant_of_forall_convexOn_regions {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hdim : Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f)
    (hg_regions : ∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f)) :
    ConvexOn ℝ P (raySecant P f) := by
  have hconv_int := convexOn_interior_raySecant_of_forall_convexOn_regions hP hint hdim hf_cont
    hf_diff hf_ray hg_regions
  have hcl : closure (interior P) = P := by
    rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hint,
      hP.isCompact.isClosed.closure_eq]
  have hcl_conv : ConvexOn ℝ (closure (interior P)) (raySecant P f) :=
    hconv_int.closure_of_continuousOn (by rw [hcl]; exact continuousOn_raySecant hP hint hf_cont)
  rwa [hcl] at hcl_conv

/-- **Lemma 3 (nonnegative orthant specialization)**: for a polytope `P ⊆ ℝ^n_+` in
`EuclideanSpace ℝ (Fin n)`, `convexOn_raySecant_of_forall_convexOn_regions` holds unconditionally
for every dimension `n : ℕ` (including `n = 1`). -/
theorem convexOn_raySecant_of_subset_nonneg {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hnonneg : ∀ x ∈ P, ∀ i : Fin n, 0 ≤ x i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f P)
    (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) (hf_ray : IsRayConcaveOn P f)
    (hg_regions : ∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f)) :
    ConvexOn ℝ P (raySecant P f) := by
  refine convexOn_raySecant_of_forall_convexOn_regions hP hint ?_ hf_cont hf_diff hf_ray
    hg_regions
  rcases eq_or_ne n 1 with rfl | hn
  · right
    intro h0int
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (0 : EuclideanSpace ℝ (Fin 1)) h0int
    let x : EuclideanSpace ℝ (Fin 1) := (-(r / 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hxP : x ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonpos (by linarith)]
      have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
      rw [hsingle, mul_one]; linarith
    have hx0 := hnonneg x hxP 0
    have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    simp only [x, PiLp.smul_apply, smul_eq_mul, hs0] at hx0
    linarith
  · left
    simpa [finrank_euclideanSpace_fin] using hn

omit [FiniteDimensional ℝ E] in
private lemma raySecant_le_of_isRayConcaveOn {P : Set E} (hP : Convex.IsPolytope P)
    {f : E → ℝ} (hf_ray : IsRayConcaveOn P f) {v : E} (hvP : v ∈ P) :
    raySecant P f v ≤ f v := by
  by_cases hv : v = 0
  · subst hv; rw [raySecant_zero]
  · have hconc := (isRayConcaveOn_iff_concaveOn_segment hP.isCompact hP.convex).mp hf_ray v hvP hv
    have hwm := rayWeight_mem_Icc hP.isCompact hvP hv
    have hcomb := rayWeight_comb hP.isCompact hvP hv
    have hineq := hconc.2 (left_mem_segment ℝ (rayEntry P v) (rayExit P v))
      (right_mem_segment ℝ (rayEntry P v) (rayExit P v)) hwm.1 (sub_nonneg.mpr hwm.2)
      (add_sub_cancel _ _)
    rw [hcomb] at hineq
    simpa [raySecant_of_ne_zero hv, smul_eq_mul] using hineq

omit [FiniteDimensional ℝ E] in
private lemma le_raySecant_of_isConvexMinorantOn {P : Set E} (hP : Convex.IsPolytope P)
    {f h : E → ℝ} (hh : Convex.IsConvexMinorantOn P f h) {v : E} (hvP : v ∈ P) :
    h v ≤ raySecant P f v := by
  by_cases hv : v = 0
  · subst hv; rw [raySecant_zero]; exact hh.2 0 hvP
  · have hwm := rayWeight_mem_Icc hP.isCompact hvP hv
    have hcomb := rayWeight_comb hP.isCompact hvP hv
    have hentP := rayEntry_mem hP.isCompact hvP hv
    have hexP := rayExit_mem hP.isCompact hvP hv
    have hineq := hh.1.2 hentP hexP hwm.1 (sub_nonneg.mpr hwm.2) (add_sub_cancel _ _)
    rw [hcomb] at hineq
    rw [raySecant_of_ne_zero hv]
    simp only [smul_eq_mul] at hineq
    exact hineq.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hh.2 _ hentP) hwm.1)
      (mul_le_mul_of_nonneg_left (hh.2 _ hexP) (sub_nonneg.mpr hwm.2)))

/-- **Theorem 1 (`\label{thm:main}`)**: if `P` is a full-dimensional polytope with
`Module.finrank ℝ E ≠ 1 ∨ 0 ∉ interior P`, `f` is continuous on `P` and `C¹` on `P \ {0}`,
ray-concave on `P`, and convex on every facet of `P`, and if `raySecant P f` is positively
homogeneous on `P`, then `raySecant P f` is the convex envelope of `f` on `P`. -/
theorem isConvexEnvelopeOn_raySecant {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hdim : Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) (hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f)
    (hghom : IsPositivelyHomogeneousOn P (raySecant P f)) :
    Convex.IsConvexEnvelopeOn P f (raySecant P f) := by
  have hg_regions : ∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f) := fun B hB ↦
    convexOn_raySecant_of_mem_fullDimRegions hP hf_facet hB
      (hghom.mono (subset_of_mem_fullDimRegions hB))
  have hg_conv : ConvexOn ℝ P (raySecant P f) :=
    convexOn_raySecant_of_forall_convexOn_regions hP hint hdim hf_cont hf_diff hf_ray hg_regions
  refine ⟨⟨hg_conv, fun v hvP ↦ raySecant_le_of_isRayConcaveOn hP hf_ray hvP⟩,
    fun h hh v hvP ↦ le_raySecant_of_isConvexMinorantOn hP hh hvP⟩

/-- Specialization of Theorem 1 when `f` is `C¹` on all of `P`. -/
theorem isConvexEnvelopeOn_raySecant_of_contDiffOn {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hdim : Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f P)
    (hf_ray : IsRayConcaveOn P f) (hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f)
    (hghom : IsPositivelyHomogeneousOn P (raySecant P f)) :
    Convex.IsConvexEnvelopeOn P f (raySecant P f) :=
  isConvexEnvelopeOn_raySecant hP hint hdim hf_diff.continuousOn
    (hf_diff.mono sdiff_subset) hf_ray hf_facet hghom

/-- Agreement of `raySecant P f` with the canonical supremum envelope `Convex.convexEnvelopeOf P f`
on `P` under the hypotheses of Theorem 1. -/
theorem eqOn_convexEnvelopeOf_raySecant {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hdim : Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) (hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f)
    (hghom : IsPositivelyHomogeneousOn P (raySecant P f)) :
    Set.EqOn (raySecant P f) (Convex.convexEnvelopeOf P f) P := by
  have henv := isConvexEnvelopeOn_raySecant hP hint hdim hf_cont hf_diff hf_ray hf_facet hghom
  have heq := ((Convex.isConvexEnvelopeOf_of_convex hP.convex).mpr henv).eqOn_convexEnvelopeOf
  rwa [hP.convex.convexHull_eq] at heq

end Lemma3AndTheorem1

/-! ### 2. Section 3.3: Positive Homogeneity Characterizations and Corollary 1 -/

section HomogeneityAndCorollary1

section CompactRayValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `raySecant P f` agrees with `f` at the ray entry point `rayEntry P v` when `v ∈ P \ {0}`. -/
theorem raySecant_rayEntry_eq {P : Set E} (hP : IsCompact P) (f : E → ℝ)
    {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    raySecant P f (rayEntry P v) = f (rayEntry P v) := by
  by_cases h0 : rayEntry P v = 0
  · rw [h0, raySecant_zero]
  · have hent_sc : 0 < rayEntryScalar P v := by
      have hnn := rayEntryScalar_nonneg hP hvP hv
      exact lt_of_le_of_ne hnn fun heq ↦ h0 (by rw [rayEntry_def, ← heq, zero_smul])
    have hne : (rayScalarSet P v).Nonempty := ⟨1, one_mem_rayScalarSet hvP⟩
    have hent_eq : rayEntry P (rayEntry P v) = rayEntry P v := by
      rw [rayEntry_def]; exact rayEntry_smul_pos hP hv hne hent_sc
    have hex_eq : rayExit P (rayEntry P v) = rayExit P v := by
      rw [rayEntry_def]; exact rayExit_smul_pos hP hv hne hent_sc
    have hcomb : rayEntry P v =
        (1 : ℝ) • rayEntry P (rayEntry P v) + (1 - 1 : ℝ) • rayExit P (rayEntry P v) := by
      rw [hent_eq, one_smul, sub_self, zero_smul, add_zero]
    simpa [hent_eq] using raySecant_eq_of_convexComb (f := f) h0 hcomb

/-- `raySecant P f` agrees with `f` at the ray exit point `rayExit P v` when `v ∈ P \ {0}`. -/
theorem raySecant_rayExit_eq {P : Set E} (hP : IsCompact P) (f : E → ℝ)
    {v : E} (hvP : v ∈ P) (hv : v ≠ 0) :
    raySecant P f (rayExit P v) = f (rayExit P v) := by
  have hex_sc : 0 < rayExitScalar P v := rayExitScalar_pos hP hvP hv
  have h0 : rayExit P v ≠ 0 := smul_ne_zero hex_sc.ne' hv
  have hne : (rayScalarSet P v).Nonempty := ⟨1, one_mem_rayScalarSet hvP⟩
  have hent_eq : rayEntry P (rayExit P v) = rayEntry P v := by
    rw [rayExit_def]; exact rayEntry_smul_pos hP hv hne hex_sc
  have hex_eq : rayExit P (rayExit P v) = rayExit P v := by
    rw [rayExit_def]; exact rayExit_smul_pos hP hv hne hex_sc
  have hcomb : rayExit P v =
      (0 : ℝ) • rayEntry P (rayExit P v) + (1 - 0 : ℝ) • rayExit P (rayExit P v) := by
    rw [hex_eq, zero_smul, zero_add, sub_zero, one_smul]
  simpa [hex_eq] using raySecant_eq_of_convexComb (f := f) h0 hcomb

/-- **Lemma 4 (part 1)**: if `0 ∈ P` (with `P` compact), then `raySecant P f` is positively
homogeneous on `P` iff `f 0 = 0`. -/
theorem isPositivelyHomogeneousOn_raySecant_iff_map_zero {P : Set E} (hP : IsCompact P)
    (h0 : (0 : E) ∈ P) (f : E → ℝ) :
    IsPositivelyHomogeneousOn P (raySecant P f) ↔ f 0 = 0 := by
  refine ⟨fun hhom ↦ ?_, fun hf0 v hvP t ht htvP ↦ ?_⟩
  · simpa [raySecant_zero] using hhom.map_zero h0
  · by_cases hv : v = 0
    · subst hv; simp [raySecant_zero, hf0]
    · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
      have hne : (rayScalarSet P v).Nonempty := ⟨1, one_mem_rayScalarSet hvP⟩
      have hex_eq : rayExit P (t • v) = rayExit P v := rayExit_smul_pos hP hv hne ht
      have hsc_eq : rayExitScalar P (t • v) * t = rayExitScalar P v := by
        have h1 : (rayExitScalar P (t • v) * t) • v = rayExitScalar P v • v := by
          simpa [rayExit_def, smul_smul] using hex_eq
        exact smul_left_injective ℝ hv h1
      have hsec_v : raySecant P f v = (rayExitScalar P v)⁻¹ * f (rayExit P v) := by
        have hpos := rayExitScalar_pos hP hvP hv
        have hent0 := rayEntryScalar_eq_zero_of_zero_mem h0 v
        have hne_sc : rayExitScalar P v ≠ rayEntryScalar P v := by linarith
        rw [raySecant_of_ne_zero hv, rayEntry_eq_zero_of_zero_mem h0 v, hf0, mul_zero, zero_add,
          rayWeight_def, ite_eq_right (fun h ↦ absurd h hne_sc), hent0, sub_zero]
        have h1sub : 1 - (rayExitScalar P v - 1) / rayExitScalar P v = (rayExitScalar P v)⁻¹ := by
          field_simp [hpos.ne']; ring
        rw [h1sub]
      have hsec_tv : raySecant P f (t • v) = (rayExitScalar P (t • v))⁻¹ * f (rayExit P v) := by
        have hpos := rayExitScalar_pos hP htvP htv
        have hent0 := rayEntryScalar_eq_zero_of_zero_mem h0 (t • v)
        have hne_sc : rayExitScalar P (t • v) ≠ rayEntryScalar P (t • v) := by linarith
        rw [raySecant_of_ne_zero htv, rayEntry_eq_zero_of_zero_mem h0 (t • v), hf0, mul_zero,
          zero_add, hex_eq, rayWeight_def, ite_eq_right (fun h ↦ absurd h hne_sc), hent0,
          sub_zero]
        have h1sub : 1 - (rayExitScalar P (t • v) - 1) / rayExitScalar P (t • v) =
            (rayExitScalar P (t • v))⁻¹ := by
          field_simp [hpos.ne']; ring
        rw [h1sub]
      rw [hsec_tv, hsec_v, ← hsc_eq, mul_inv]
      field_simp [ht.ne']

/-- **Remark 1 / Section 3.3 shift invariance**: shifting `f` and `g` by a constant `c` preserves
the convex-envelope relation on `P`. -/
theorem isConvexEnvelopeOn_sub_const_iff {P : Set E} (f g : E → ℝ) (c : ℝ) :
    Convex.IsConvexEnvelopeOn P f g ↔
      Convex.IsConvexEnvelopeOn P (fun x ↦ f x - c) (fun x ↦ g x - c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [sub_eq_add_neg] using h.add_const (-c)
  · simpa [sub_add_cancel] using h.add_const c

/-- Computing `Convex.convexEnvelopeOf P f` via an envelope `gHat` of `f - f 0`. -/
theorem convexEnvelopeOf_eq_add_const_of_sub {P : Set E} (hP : Convex ℝ P) {f gHat : E → ℝ}
    (hhat : Convex.IsConvexEnvelopeOn P (fun x ↦ f x - f 0) gHat) :
    Convex.IsConvexEnvelopeOn P f (fun x ↦ gHat x + f 0) ∧
      Set.EqOn (fun x ↦ gHat x + f 0) (Convex.convexEnvelopeOf P f) P := by
  have henv : Convex.IsConvexEnvelopeOn P f (fun x ↦ gHat x + f 0) := by
    simpa [sub_add_cancel] using hhat.add_const (f 0)
  have heq := ((Convex.isConvexEnvelopeOf_of_convex hP).mpr henv).eqOn_convexEnvelopeOf
  rw [hP.convexHull_eq] at heq
  exact ⟨henv, heq⟩

/-- **Lemma 5 (coordinate-free)**: if `0 ∉ P` (with `P` compact), then `raySecant P f` is
positively homogeneous on `P` iff `f (v⁻) / α⁻(v) = f (v⁺) / α⁺(v)` for all `v ∈ P`, in which
case `raySecant P f v` equals both common ratios. -/
theorem isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem {P : Set E} (hP : IsCompact P)
    (h0 : (0 : E) ∉ P) (f : E → ℝ) :
    (IsPositivelyHomogeneousOn P (raySecant P f) ↔
      ∀ v ∈ P, f (rayEntry P v) / rayEntryScalar P v = f (rayExit P v) / rayExitScalar P v) ∧
      (IsPositivelyHomogeneousOn P (raySecant P f) →
        ∀ v ∈ P, raySecant P f v = f (rayEntry P v) / rayEntryScalar P v ∧
          raySecant P f v = f (rayExit P v) / rayExitScalar P v) := by
  have hval : IsPositivelyHomogeneousOn P (raySecant P f) →
      ∀ v ∈ P, raySecant P f v = f (rayEntry P v) / rayEntryScalar P v ∧
        raySecant P f v = f (rayExit P v) / rayExitScalar P v := by
    intro hhom v hvP
    have hv : v ≠ 0 := fun h ↦ h0 (h ▸ hvP)
    have hα_en := rayEntryScalar_pos_of_zero_notMem hP h0 hvP
    have hα_ex := rayExitScalar_pos hP hvP hv
    have hen_mem := rayEntry_mem hP hvP hv
    have hex_mem := rayExit_mem hP hvP hv
    have h1 := hhom v hvP (rayEntryScalar P v) hα_en hen_mem
    have h2 := hhom v hvP (rayExitScalar P v) hα_ex hex_mem
    rw [← rayEntry_def, raySecant_rayEntry_eq hP f hvP hv] at h1
    rw [← rayExit_def, raySecant_rayExit_eq hP f hvP hv] at h2
    exact ⟨(eq_div_iff hα_en.ne').mpr (by linarith), (eq_div_iff hα_ex.ne').mpr (by linarith)⟩
  refine ⟨⟨fun hhom v hvP ↦ ?_, fun hratio ↦ ?_⟩, hval⟩
  · obtain ⟨h1, h2⟩ := hval hhom v hvP
    exact h1.symm.trans h2
  · have hg_eq : ∀ v ∈ P, raySecant P f v = f (rayExit P v) / rayExitScalar P v := fun v hvP ↦ by
      have hv : v ≠ 0 := fun h ↦ h0 (h ▸ hvP)
      have hα_en := rayEntryScalar_pos_of_zero_notMem hP h0 hvP
      have hα_ex := rayExitScalar_pos hP hvP hv
      have hcomb := rayWeight_comb hP hvP hv
      have hsc_comb : rayWeight P v * rayEntryScalar P v +
          (1 - rayWeight P v) * rayExitScalar P v = 1 := by
        apply smul_left_injective ℝ hv
        simpa [rayEntry_def, rayExit_def, smul_smul, add_smul] using hcomb
      have hr := hratio v hvP
      have hfn : f (rayEntry P v) = rayEntryScalar P v * (f (rayExit P v) / rayExitScalar P v) := by
        rw [← hr]; field_simp [hα_en.ne']
      calc
        raySecant P f v
            = rayWeight P v * (rayEntryScalar P v * (f (rayExit P v) / rayExitScalar P v)) +
                (1 - rayWeight P v) * f (rayExit P v) := by rw [raySecant_of_ne_zero hv, hfn]
        _ = (rayWeight P v * rayEntryScalar P v + (1 - rayWeight P v) * rayExitScalar P v) *
              (f (rayExit P v) / rayExitScalar P v) := by
            field_simp [hα_ex.ne']
        _ = f (rayExit P v) / rayExitScalar P v := by rw [hsc_comb, one_mul]
    intro v hvP t ht htvP
    have hv : v ≠ 0 := fun h ↦ h0 (h ▸ hvP)
    have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
    have hne : (rayScalarSet P v).Nonempty := ⟨1, one_mem_rayScalarSet hvP⟩
    have hex_eq : rayExit P (t • v) = rayExit P v := rayExit_smul_pos hP hv hne ht
    have hsc_eq : rayExitScalar P (t • v) * t = rayExitScalar P v := by
      have h1 : (rayExitScalar P (t • v) * t) • v = rayExitScalar P v • v := by
        simpa [rayExit_def, smul_smul] using hex_eq
      exact smul_left_injective ℝ hv h1
    rw [hg_eq (t • v) htvP, hg_eq v hvP, hex_eq]
    have hpos := rayExitScalar_pos hP htvP htv
    rw [← hsc_eq]
    field_simp [hpos.ne', ht.ne']

end CompactRayValues

section HyperplaneHomogeneityAndCorollary1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 4 (part 2)**: if `0 ∈ P`, `f 0 = 0`, and `IsOutHyperplaneVec P F aOut`, then
`raySecant P f v = ⟪aOut, v⟫ * f (rayExit P v)` on `regionOrigin P F`. -/
theorem raySecant_eq_inner_mul_rayExit_of_map_zero {P F : Set E} (hP : Convex.IsPolytope P)
    (h0 : (0 : E) ∈ P) {aOut : E} (ha : IsOutHyperplaneVec P F aOut) {f : E → ℝ}
    (hf0 : f 0 = 0) {v : E} (hvB : v ∈ regionOrigin P F) :
    raySecant P f v = ⟪aOut, v⟫ * f (rayExit P v) := by
  by_cases hv : v = 0
  · subst hv; simp [raySecant_zero, hf0]
  · have hvF := ((mem_regionOrigin_iff.mp hvB).2.resolve_left hv).2
    rw [raySecant_eq_of_mem_regionOrigin hP h0 ha f hvB, hf0, mul_zero, zero_add,
      ← ha.rayExit_eq_inv_inner_smul hvF]

/-- **Lemma 5 (hyperplane form)**: for a full-dimensional polytope `P` with `0 ∉ P`,
`raySecant P f` is positively homogeneous on `P` iff `⟪aIn, v⟫ * f (v⁻) = ⟪aOut, v⟫ * f (v⁺)`
on every `regionPair P F₁ F₂` with hyperplane vectors `aIn, aOut`, in which case
`raySecant P f v = ⟪aIn, v⟫ * f (v⁻) = ⟪aOut, v⟫ * f (v⁺)`. -/
theorem isPositivelyHomogeneousOn_raySecant_iff_hyperplane_of_zero_notMem
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (h0 : (0 : E) ∉ P) (f : E → ℝ) :
    (IsPositivelyHomogeneousOn P (raySecant P f) ↔
      ∀ {F₁ F₂ : Set E} {aIn aOut v : E},
        IsInHyperplaneVec P F₁ aIn → IsOutHyperplaneVec P F₂ aOut →
          v ∈ regionPair P F₁ F₂ →
          ⟪aIn, v⟫ * f (rayEntry P v) = ⟪aOut, v⟫ * f (rayExit P v)) ∧
      (IsPositivelyHomogeneousOn P (raySecant P f) →
        ∀ {F₁ F₂ : Set E} {aIn aOut v : E},
          IsInHyperplaneVec P F₁ aIn → IsOutHyperplaneVec P F₂ aOut →
            v ∈ regionPair P F₁ F₂ →
            raySecant P f v = ⟪aIn, v⟫ * f (rayEntry P v) ∧
              raySecant P f v = ⟪aOut, v⟫ * f (rayExit P v)) := by
  have hcf := isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem hP.isCompact h0 f
  have hval : IsPositivelyHomogeneousOn P (raySecant P f) →
      ∀ {F₁ F₂ : Set E} {aIn aOut v : E},
        IsInHyperplaneVec P F₁ aIn → IsOutHyperplaneVec P F₂ aOut →
          v ∈ regionPair P F₁ F₂ →
          raySecant P f v = ⟪aIn, v⟫ * f (rayEntry P v) ∧
            raySecant P f v = ⟪aOut, v⟫ * f (rayExit P v) := by
    intro hhom F₁ F₂ aIn aOut v haIn haOut hvB
    obtain ⟨hvP, -, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
    obtain ⟨h1, h2⟩ := hcf.2 hhom v hvP
    rw [haIn.rayEntryScalar_eq_inv_inner hv₁, div_inv_eq_mul, mul_comm] at h1
    rw [haOut.rayExitScalar_eq_inv_inner hv₂, div_inv_eq_mul, mul_comm] at h2
    exact ⟨h1, h2⟩
  refine ⟨⟨fun hhom _ _ _ _ _ haIn haOut hvB ↦ ?_, fun hhyp ↦ hcf.1.mpr fun v hvP ↦ ?_⟩, hval⟩
  · obtain ⟨h1, h2⟩ := hval hhom haIn haOut hvB
    exact h1.symm.trans h2
  · rcases subsingleton_or_nontrivial E with _ | _
    · exact False.elim (h0 (Subsingleton.elim 0 v ▸ hvP))
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.mp ((biUnion_fullDimRegions_eq hP hint).symm ▸ hvP)
      rw [fullDimRegions_of_zero_notMem h0] at hB
      obtain ⟨F₁, F₂, hF₁, hF₂, rfl, hintB⟩ := hB
      obtain ⟨aIn, haIn, -⟩ :=
        existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hintB
      obtain ⟨aOut, haOut, -⟩ :=
        existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hintB
      obtain ⟨-, -, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
      have heq := hhyp haIn haOut hvB
      have ha1 : ⟪aIn, v⟫ = (rayEntryScalar P v)⁻¹ := by
        rw [haIn.rayEntryScalar_eq_inv_inner hv₁, inv_inv]
      have ha2 : ⟪aOut, v⟫ = (rayExitScalar P v)⁻¹ := by
        rw [haOut.rayExitScalar_eq_inv_inner hv₂, inv_inv]
      rw [ha1, ha2, inv_mul_eq_div, inv_mul_eq_div] at heq
      exact heq

/-- If `f` is positively homogeneous on a compact set `P`, then `raySecant P f` agrees with `f`
on `P`. -/
theorem raySecant_eq_self_of_isPositivelyHomogeneousOn {P : Set E} (hP : IsCompact P)
    {f : E → ℝ} (hf_hom : IsPositivelyHomogeneousOn P f) : Set.EqOn (raySecant P f) f P := by
  intro v hvP
  by_cases hv : v = 0
  · subst hv; rw [raySecant_zero]
  · have hwm := rayWeight_mem_Icc hP hvP hv
    have hcomb := rayWeight_comb hP hvP hv
    have hex_sc := rayExitScalar_pos hP hvP hv
    have hex_eq : f (rayExit P v) = rayExitScalar P v * f v :=
      hf_hom v hvP (rayExitScalar P v) hex_sc (rayExit_mem hP hvP hv)
    have hen_eq : f (rayEntry P v) = rayEntryScalar P v * f v := by
      by_cases h0 : (0 : E) ∈ P
      · rw [rayEntry_eq_zero_of_zero_mem h0, rayEntryScalar_eq_zero_of_zero_mem h0,
          hf_hom.map_zero h0, zero_mul]
      · exact hf_hom v hvP (rayEntryScalar P v) (rayEntryScalar_pos_of_zero_notMem hP h0 hvP)
          (rayEntry_mem hP hvP hv)
    have hsc_comb : rayWeight P v * rayEntryScalar P v +
        (1 - rayWeight P v) * rayExitScalar P v = 1 := by
      apply smul_left_injective ℝ hv
      simpa [rayEntry_def, rayExit_def, smul_smul, add_smul] using hcomb
    rw [raySecant_of_ne_zero hv, hen_eq, hex_eq]
    calc
      rayWeight P v * (rayEntryScalar P v * f v) +
          (1 - rayWeight P v) * (rayExitScalar P v * f v)
          = (rayWeight P v * rayEntryScalar P v + (1 - rayWeight P v) * rayExitScalar P v) *
              f v := by ring
      _ = f v := by rw [hsc_comb, one_mul]

/-- Every positively homogeneous function on a compact convex set `P` is ray-concave (in fact
ray-linear) on `P`. -/
theorem isRayConcaveOn_of_isPositivelyHomogeneousOn {P : Set E} (hP : IsCompact P)
    (hconv : Convex ℝ P) {f : E → ℝ} (hf_hom : IsPositivelyHomogeneousOn P f) :
    IsRayConcaveOn P f := by
  rw [isRayConcaveOn_iff_concaveOn_segment hP hconv]
  intro v hvP hv
  have hseg_sub : segment ℝ (rayEntry P v) (rayExit P v) ⊆ P :=
    hconv.segment_subset (rayEntry_mem hP hvP hv) (rayExit_mem hP hvP hv)
  refine ⟨convex_segment _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem_comb : a • x + b • y ∈ segment ℝ (rayEntry P v) (rayExit P v) :=
    (convex_segment _ _) hx hy ha hb hab
  have hray_val : ∀ z ∈ segment ℝ (rayEntry P v) (rayExit P v),
      f z = (⟪v, z⟫ / ‖v‖ ^ 2) * f v := fun z hz ↦ by
    have hz_img : z ∈ (fun θ : ℝ ↦ (1 - θ) • rayEntry P v + θ • rayExit P v) '' Icc 0 1 := by
      rwa [← segment_eq_image]
    obtain ⟨t, ht, htz⟩ := hz_img
    dsimp only at htz
    have ht_eq : z = ((1 - t) * rayEntryScalar P v + t * rayExitScalar P v) • v := by
      rw [← htz, rayEntry_def, rayExit_def, smul_smul, smul_smul, ← add_smul]
    set α : ℝ := (1 - t) * rayEntryScalar P v + t * rayExitScalar P v
    have hα_nn : 0 ≤ α := by
      have h1 := rayEntryScalar_nonneg hP hvP hv
      have h2 := rayExitScalar_pos hP hvP hv
      nlinarith [ht.1, ht.2]
    have hfz : f z = α * f v := by
      rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
      · have hz0 : z = 0 := by rw [ht_eq, ← hα0, zero_smul]
        rw [hz0, ← hα0, zero_mul]
        exact hf_hom.map_zero (hz0 ▸ hseg_sub hz)
      · rw [ht_eq]; exact hf_hom v hvP α hαpos (ht_eq ▸ hseg_sub hz)
    have hinner : ⟪v, z⟫ / ‖v‖ ^ 2 = α := by
      rw [ht_eq, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ α (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
    rw [hfz, hinner]
  rw [hray_val _ hmem_comb, hray_val _ hx, hray_val _ hy, inner_add_right, inner_smul_right,
    inner_smul_right]
  simp only [smul_eq_mul]
  ring_nf
  exact le_rfl

/-- **Corollary 1 (`\label{cor:f_homogeneous}`, convex case)**: if `f` is `C¹` on a
full-dimensional polytope `P`, convex over every facet of `P`, and positively homogeneous on `P`,
then `f` is convex on `P` (valid in every dimension including `n = 1`). -/
theorem convexOn_of_isPositivelyHomogeneousOn [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f P)
    (hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f)
    (hf_hom : IsPositivelyHomogeneousOn P f) :
    ConvexOn ℝ P f := by
  by_cases h0int : (0 : E) ∈ interior P
  · have hf0 : f 0 = 0 := hf_hom.map_zero (interior_subset h0int)
    have hf_d0 : DifferentiableAt ℝ f 0 :=
      (hf_diff.differentiableOn one_ne_zero).differentiableAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds h0int) interior_subset)
    have hlin : ∀ x ∈ P, f x = fderiv ℝ f 0 x := fun x hxP ↦ by
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (t • x)) (fderiv ℝ f 0 x) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
          simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x
        convert hf_d0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
        rfl
      have hslope := HasDerivAt.tendsto_slope_zero_right hderiv
      have hev : (fun t : ℝ ↦ t⁻¹ • (f ((0 + t) • x) - f ((0 : ℝ) • x))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ ↦ f x := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have htxP : t • x ∈ P := by
          simpa using hP.convex (interior_subset h0int) hxP (sub_nonneg.mpr ht.2.le) ht.1.le
            (sub_add_cancel 1 t)
        simp only [zero_add, zero_smul]
        rw [hf_hom x hxP t ht.1 htxP, hf0, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht.1.ne']
      exact (tendsto_nhds_unique hslope (tendsto_const_nhds.congr' hev.symm)).symm
    refine ⟨hP.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [hlin _ (hP.convex hx hy ha hb hab), hlin x hx, hlin y hy, map_add, map_smul, map_smul]
  · have hEq := raySecant_eq_self_of_isPositivelyHomogeneousOn hP.isCompact hf_hom
    have henv := isConvexEnvelopeOn_raySecant_of_contDiffOn hP hint (Or.inr h0int) hf_diff
      (isRayConcaveOn_of_isPositivelyHomogeneousOn hP.isCompact hP.convex hf_hom) hf_facet
      (hf_hom.congr hEq.symm)
    exact henv.convexOn.congr hEq

/-- **Corollary 1 (`\label{cor:f_homogeneous}`, concave case)**: if `f` is `C¹` on a
full-dimensional polytope `P`, concave over every facet of `P`, and positively homogeneous on `P`,
then `f` is concave on `P` (valid in every dimension including `n = 1`). -/
theorem concaveOn_of_isPositivelyHomogeneousOn [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f P)
    (hf_facet : ∀ F, Convex.IsFacet P F → ConcaveOn ℝ F f)
    (hf_hom : IsPositivelyHomogeneousOn P f) :
    ConcaveOn ℝ P f := by
  refine neg_convexOn_iff.mp <| convexOn_of_isPositivelyHomogeneousOn hP hint hf_diff.neg
    (fun F hF ↦ neg_convexOn_iff.mpr (hf_facet F hF)) fun v hvP t ht htvP ↦ ?_
  simp only [Pi.neg_apply, hf_hom v hvP t ht htvP, mul_neg]

end HyperplaneHomogeneityAndCorollary1

end HomogeneityAndCorollary1

end Papers.arxiv_2105_03532
