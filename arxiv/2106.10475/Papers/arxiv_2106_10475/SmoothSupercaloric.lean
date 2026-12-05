module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.MeanValueTheorem
import Papers.arxiv_2106_10475.PiniWatsonInequality

/-!
# Smooth Characterization of Supercaloric and Subcaloric Functions

This module proves that a $C^2$ function $u$ on an open set $\Omega \subseteq \mathbb{R}^{N+1}$
($N \ge 1$) is supercaloric on $\Omega$ if and only if $H u \le 0$ on $\Omega$, and subcaloric
on $\Omega$ if and only if $H u \ge 0$ on $\Omega$ (`arXiv:2106.10475v1`, Appendix B,
lines 374–376).

## Main declarations

* `Papers.arxiv_2106_10475.isSupercaloricOn_iff_heatOp_nonpos`:
  for $u \in C^2(\Omega)$, `IsSupercaloricOn u Ω ↔ ∀ z ∈ Ω, heatOp u z ≤ 0`.
* `Papers.arxiv_2106_10475.isSubcaloricOn_iff_heatOp_nonneg`:
  for $u \in C^2(\Omega)$, `IsSubcaloricOn u Ω ↔ ∀ z ∈ Ω, 0 ≤ heatOp u z`.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 374–376): characterization of $C^2$ supercaloric and
  subcaloric functions via the sign of the heat operator $H u = \Delta_x u - \partial_t u$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Differential Sign Characterization of $C^2$ Supercaloric Functions -/

private lemma isSupercaloricOn_of_heatOp_nonpos {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_H : ∀ z ∈ Ω, heatOp u z ≤ 0) :
    IsSupercaloricOn u Ω := by
  have hu_cont : ContinuousOn u Ω := hu_cd.continuousOn
  rw [isSupercaloricOn_iff]
  refine ⟨hu_cont.lowerSemicontinuousOn, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hsub⟩ := exists_closure_piniWatsonBall_subset hN (hΩ.mem_nhds hz₀)
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  have hcl_sub : closure (piniWatsonBall z₀ r) ⊆ Ω := hsub r hr hrr₀
  refine ⟨integrableOn_mul_watsonKernel_sub_of_continuousOn hN z₀ hr (hu_cont.mono hcl_sub), ?_⟩
  let V : Set (SpaceTime N) := parabolicDilate z₀ r ⁻¹' Ω
  have hV_open : IsOpen V := hΩ.preimage (continuous_parabolicDilate z₀ r)
  have hV_sub : closure (piniWatsonBall 0 1) ⊆ V := by
    intro ζ hζ
    apply hcl_sub
    rw [← parabolicDilate_image_closure_piniWatsonBall hN z₀ hr]
    exact ⟨ζ, hζ, rfl⟩
  have huv_cd : ContDiffOn ℝ 2 (u ∘ parabolicDilate z₀ r) V :=
    hu_cd.comp ((contDiff_parabolicDilate z₀ r).of_le (by simp)).contDiffOn
      (Set.mapsTo_preimage _ _)
  have huv_H : ∀ ζ ∈ closure (piniWatsonBall 0 1), heatOp (u ∘ parabolicDilate z₀ r) ζ ≤ 0 := by
    intro ζ hζ
    have hz_mem : parabolicDilate z₀ r ζ ∈ Ω := hV_sub hζ
    have hd_u : DifferentiableAt ℝ u (parabolicDilate z₀ r ζ) :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by norm_num)
    have hpt : ((parabolicDilate z₀ r ζ).1, z₀.2 + r * ζ.2) = parabolicDilate z₀ r ζ := by
      ext <;> simp [parabolicDilate_apply]
    have hd_t : DifferentiableAt ℝ (fun t ↦ u ((parabolicDilate z₀ r ζ).1, t))
        (z₀.2 + r * ζ.2) := by
      have hd_u' : DifferentiableAt ℝ u ((parabolicDilate z₀ r ζ).1, z₀.2 + r * ζ.2) := by
        simpa [hpt] using hd_u
      exact hd_u'.comp (z₀.2 + r * ζ.2) (differentiableAt_const _ |>.prodMk differentiableAt_id)
    rw [heatOp_comp_parabolicDilate u z₀ hr.le ζ hd_t]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hu_H _ hz_mem)
  have hu_int : IntegrableOn u (piniWatsonBall z₀ r) volume :=
    ((hu_cont.mono hcl_sub).integrableOn_compact
      (isCompact_closure_piniWatsonBall hN z₀ hr)).mono_set subset_closure
  have hle := piniWatsonAverage_one_zero_le_of_heatOp_nonpos hN hV_open huv_cd hV_sub huv_H
  rw [piniWatsonAverage_eq_parabolicDilate hN z₀ hr hu_int]
  simpa only [Function.comp_apply, parabolicDilate_zero] using hle

private lemma heatOp_nonpos_of_isSupercaloricOn {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_super : IsSupercaloricOn u Ω) :
    ∀ z ∈ Ω, heatOp u z ≤ 0 := by
  intro z₀ hz₀
  by_contra hpos
  push Not at hpos
  let U : Set (SpaceTime N) := Ω ∩ heatOp u ⁻¹' Ioi 0
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont_at : ContinuousAt (heatOp u) z :=
      (continuousOn_heatOp hΩ hu_cd).continuousAt (hΩ.mem_nhds hz.1)
    exact inter_mem (hΩ.mem_nhds hz.1) (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hz.2))
  have hz₀_U : z₀ ∈ U := ⟨hz₀, hpos⟩
  obtain ⟨r₁, hr₁, hsub₁⟩ := exists_closure_piniWatsonBall_subset hN (hU_open.mem_nhds hz₀_U)
  obtain ⟨r₂, hr₂, hsup₂⟩ := hu_super.eventually_piniWatsonAverage_le hz₀
  let r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hr_lt₁ : r < r₁ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)
  have hr_lt₂ : r < r₂ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _)
  have hcl_U : closure (piniWatsonBall z₀ r) ⊆ U := hsub₁ r hr_pos hr_lt₁
  let V : Set (SpaceTime N) := parabolicDilate z₀ r ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (continuous_parabolicDilate z₀ r)
  have hV_sub : closure (piniWatsonBall 0 1) ⊆ V := by
    intro ζ hζ
    apply hcl_U
    rw [← parabolicDilate_image_closure_piniWatsonBall hN z₀ hr_pos]
    exact ⟨ζ, hζ, rfl⟩
  have hnegu_cd : ContDiffOn ℝ 2 (-u) U := (hu_cd.mono inter_subset_left).neg
  have hv_cd : ContDiffOn ℝ 2 ((-u) ∘ parabolicDilate z₀ r) V :=
    hnegu_cd.comp ((contDiff_parabolicDilate z₀ r).of_le (by simp)).contDiffOn
      (Set.mapsTo_preimage _ _)
  have hv_H : ∀ ζ ∈ closure (piniWatsonBall 0 1),
      heatOp ((-u) ∘ parabolicDilate z₀ r) ζ < 0 := by
    intro ζ hζ
    have hz_mem : parabolicDilate z₀ r ζ ∈ U := hV_sub hζ
    have hd_u : DifferentiableAt ℝ u (parabolicDilate z₀ r ζ) :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hz_mem.1)).differentiableAt (by norm_num)
    have hpt : ((parabolicDilate z₀ r ζ).1, z₀.2 + r * ζ.2) = parabolicDilate z₀ r ζ := by
      ext <;> simp [parabolicDilate_apply]
    have hd_t : DifferentiableAt ℝ (fun t ↦ (-u) ((parabolicDilate z₀ r ζ).1, t))
        (z₀.2 + r * ζ.2) := by
      have hd_u' : DifferentiableAt ℝ (-u) ((parabolicDilate z₀ r ζ).1, z₀.2 + r * ζ.2) := by
        simpa [hpt] using hd_u.neg
      exact hd_u'.comp (z₀.2 + r * ζ.2) (differentiableAt_const _ |>.prodMk differentiableAt_id)
    rw [heatOp_comp_parabolicDilate (-u) z₀ hr_pos.le ζ hd_t, heatOp_neg]
    exact mul_neg_of_pos_of_neg hr_pos (neg_lt_zero.mpr hz_mem.2)
  have hnegu_int : IntegrableOn (-u) (piniWatsonBall z₀ r) volume :=
    ((hu_cd.continuousOn.neg.mono (hcl_U.trans inter_subset_left)).integrableOn_compact
      (isCompact_closure_piniWatsonBall hN z₀ hr_pos)).mono_set subset_closure
  have hlt := piniWatsonAverage_one_zero_lt_of_heatOp_neg hN hV_open hv_cd hV_sub hv_H
  have h0 : ((-u) ∘ parabolicDilate z₀ r) 0 = -u z₀ := by simp
  rw [h0, ← piniWatsonAverage_eq_parabolicDilate hN z₀ hr_pos hnegu_int] at hlt
  have hneg_fn : (-u) = (-1 : ℝ) • u := by ext w; simp
  rw [hneg_fn, piniWatsonAverage_smul] at hlt
  have havg_le : piniWatsonAverage r u z₀ ≤ u z₀ := hsup₂ r hr_pos hr_lt₂
  linarith

/-! ### 2. Smooth Supercaloric and Subcaloric Equivalences -/

/-- **Smooth characterization of supercaloric functions** (`arXiv:2106.10475v1`, Appendix B,
lines 374–376): a $C^2$ function $u$ on an open set $\Omega \subseteq \mathbb{R}^{N+1}$
($N \ge 1$) is supercaloric on $\Omega$ if and only if $H u \le 0$ on $\Omega$. -/
theorem isSupercaloricOn_iff_heatOp_nonpos {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) :
    IsSupercaloricOn u Ω ↔ ∀ z ∈ Ω, heatOp u z ≤ 0 :=
  ⟨heatOp_nonpos_of_isSupercaloricOn hN hΩ hu_cd, isSupercaloricOn_of_heatOp_nonpos hN hΩ hu_cd⟩

/-- **Smooth characterization of subcaloric functions** (`arXiv:2106.10475v1`, Appendix B,
lines 374–376): a $C^2$ function $u$ on an open set $\Omega \subseteq \mathbb{R}^{N+1}$
($N \ge 1$) is subcaloric on $\Omega$ if and only if $H u \ge 0$ on $\Omega$. -/
theorem isSubcaloricOn_iff_heatOp_nonneg {N : ℕ} (hN : 1 ≤ N)
    {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) :
    IsSubcaloricOn u Ω ↔ ∀ z ∈ Ω, 0 ≤ heatOp u z := by
  have hu_neg : ContDiffOn ℝ 2 (-u) Ω := hu_cd.neg
  rw [isSubcaloricOn_iff, isSupercaloricOn_iff_heatOp_nonpos hN hΩ hu_neg]
  simp_rw [heatOp_neg, neg_nonpos]

end Papers.arxiv_2106_10475

end
