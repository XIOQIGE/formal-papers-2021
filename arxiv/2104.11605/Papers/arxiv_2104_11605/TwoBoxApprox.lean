/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2104_11605.TwoBoxMonotone

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth Strongly Convex Approximation of `2`-Box Monotone Convex Functions

This module proves Theorem 3 of `arXiv:2104.11605v1`: every `2`-box monotone
convex function `Φ : C → ℝ` on an open box `C ⊆ ℝ^N` can be approximated uniformly on any compact
box `K ⊆ C` by a sequence of smooth (`C^∞`) strongly convex functions on an intermediate open box
`U` (`K ⊆ U ⊆ C`) whose Gâteaux differentials are isotone on `U`. When `Φ` is additionally
monotone on `C`, the smooth strongly convex approximants can simultaneously be chosen monotone on
`U` (generalizing the source statement from open boxes `C ⊆ (0, ∞)^N` to arbitrary open boxes
`C ⊆ ℝ^N` via shifted quadratic perturbations `ε ‖x - p₀‖ ^ 2`, and specializing back to
`C ⊆ (0, ∞)^N`).

## Main declarations

* `approx_twoBoxMonotone_convexOn`: smooth strongly convex approximation with isotone differential
  on an open box `U` (`K ⊆ U ⊆ C`) and uniform convergence on `K`.
* `approx_twoBoxMonotone_convexOn_monotoneOn`: monotone refinement when `Φ` is monotone on `C`
  for arbitrary open boxes `C ⊆ ℝ^N`.
* `approx_twoBoxMonotone_convexOn_monotoneOn_of_subset_posOrthant`: specialization to open boxes
  `C ⊆ (0, ∞)^N` preserving `U ⊆ (0, ∞)^N`.

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, Section 3):

* `\label{thmappr}` (`main.tex:674–728`): `approx_twoBoxMonotone_convexOn`,
  `approx_twoBoxMonotone_convexOn_monotoneOn`,
  `approx_twoBoxMonotone_convexOn_monotoneOn_of_subset_posOrthant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace Convolution

section MollifierApproximation

private lemma isCompact_Icc_box_of_le {N : ℕ} (a b : Fin N → ℝ) (hab : ∀ k, a k ≤ b k) :
    IsCompact {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc (a k) (b k)} :=
  (isCompactBox_def _ |>.mpr (Or.inr ⟨a, b, hab, rfl⟩)).isCompact

private lemma sum_twoBoxUpdate_sq_sub {N : ℕ} (u p₀ : EuclideanSpace ℝ (Fin N)) {i j : Fin N}
    (hij : i ≠ j) (ti tj : ℝ) :
    ‖twoBoxUpdate u i j ti tj - p₀‖ ^ 2 =
      (∑ k ∈ (Finset.univ.erase i).erase j, (u k - p₀ k) ^ 2) +
        (ti - p₀ i) ^ 2 + (tj - p₀ j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
  rw [← Finset.add_sum_erase _ _ (mem_univ j),
    ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
  have hj : twoBoxUpdate u i j ti tj j = tj := by simp [twoBoxUpdate_apply]
  have hi : twoBoxUpdate u i j ti tj i = ti := by simp [twoBoxUpdate_apply, hij]
  have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, (twoBoxUpdate u i j ti tj k - p₀ k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (u k - p₀ k) ^ 2 := by
    rw [Finset.erase_right_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [twoBoxUpdate_apply, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]
  rw [hj, hi, hrest]; ring

private lemma openBox_shrink_buffer {N : ℕ} {C K : Set (EuclideanSpace ℝ (Fin N))}
    (hC : IsOpenBox C) (hK : IsCompactBox K) (hKC : K ⊆ C) :
    ∃ (U W : Set (EuclideanSpace ℝ (Fin N))) (δ : ℝ),
      0 < δ ∧ IsOpenBox U ∧ IsOpenBox W ∧ K ⊆ U ∧ U ⊆ W ∧
      Metric.thickening (2 * δ) U ⊆ W ∧ closure W ⊆ C ∧
      (K.Nonempty → Bornology.IsBounded W) := by
  rcases isCompactBox_def K |>.mp hK with rfl | ⟨a, b, hab, rfl⟩
  · refine ⟨∅, ∅, 1, zero_lt_one, isOpenBox_empty N, isOpenBox_empty N,
      Subset.rfl, Subset.rfl, ?_, by simp, fun hne ↦ False.elim (by simp at hne)⟩
    intro x hx; simp only [Metric.thickening_empty, mem_empty_iff_false] at hx
  · rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
    · exact False.elim (hKC (a := WithLp.toLp 2 a) fun k ↦ ⟨le_rfl, hab k⟩)
    · have hcoord_sub : ∀ k : Fin N, Set.Icc (a k) (b k) ⊆ I k := fun k t ht ↦ by
        let x₀ : EuclideanSpace ℝ (Fin N) :=
          WithLp.toLp 2 (fun r : Fin N ↦ if r = k then t else a r)
        have hx₀K : x₀ ∈ {x : EuclideanSpace ℝ (Fin N) | ∀ r, x r ∈ Set.Icc (a r) (b r)} := by
          intro r; change (if r = k then t else a r) ∈ Set.Icc (a r) (b r)
          by_cases hrk : r = k
          · subst hrk; simpa using ht
          · simp [hrk, hab r]
        have hx₀_mem : x₀ k ∈ I k := hKC hx₀K k
        change (if k = k then t else a k) ∈ I k at hx₀_mem; simpa using hx₀_mem
      have hexists_eps :
          ∀ k : Fin N, ∃ ε : ℝ, 0 < ε ∧ Set.Icc (a k - 3 * ε) (b k + 3 * ε) ⊆ I k := fun k ↦ by
        obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp (hI k).1 (a k)
          (hcoord_sub k (left_mem_Icc.mpr (hab k)))
        obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp (hI k).1 (b k)
          (hcoord_sub k (right_mem_Icc.mpr (hab k)))
        let ε : ℝ := min r₁ r₂ / 4
        refine ⟨ε, by positivity, fun t ht ↦ ?_⟩
        have h3ε_lt1 : 3 * ε < r₁ := by dsimp only [ε]; linarith [min_le_left r₁ r₂]
        have h3ε_lt2 : 3 * ε < r₂ := by dsimp only [ε]; linarith [min_le_right r₁ r₂]
        rcases le_or_gt t (a k) with hta | hat
        · refine hr₁ ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hta)]; linarith [ht.1]
        · rcases le_or_gt (b k) t with hbt | htb
          · refine hr₂ ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbt)]; linarith [ht.2]
          · exact hcoord_sub k ⟨hat.le, htb.le⟩
      choose ε hε_pos hε_sub using hexists_eps
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · refine ⟨univ, univ, 1, zero_lt_one, isOpenBox_univ 0, isOpenBox_univ 0, subset_univ _,
          subset_univ _, fun x _ ↦ mem_univ x, fun x _ k ↦ k.elim0, fun _ ↦ ?_⟩
        exact (isCompact_Icc_box_of_le (fun k ↦ k.elim0) (fun k ↦ k.elim0)
          fun k ↦ k.elim0).isBounded.subset fun x _ k ↦ k.elim0
      · have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
        let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
        have hδ_pos : 0 < δ := by
          obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ε
          dsimp only [δ]; rw [hk₀]; exact hε_pos k₀
        let U : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ k, x k ∈ Ioo (a k - δ) (b k + δ)}
        let W : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ k, x k ∈ Ioo (a k - 3 * δ) (b k + 3 * δ)}
        have hthick : Metric.thickening (2 * δ) U ⊆ W := fun x hx k ↦ by
          obtain ⟨y, hyU, hdist⟩ := Metric.mem_thickening_iff.mp hx
          have hnorm := PiLp.norm_apply_le (x - y) k
          rw [Real.norm_eq_abs, PiLp.sub_apply] at hnorm; rw [dist_eq_norm] at hdist
          have hc := abs_sub_lt_iff.mp (hnorm.trans_lt hdist)
          exact ⟨by linarith [hc.2, (hyU k).1], by linarith [hc.1, (hyU k).2]⟩
        let K_W : Set (EuclideanSpace ℝ (Fin N)) :=
          {x | ∀ k, x k ∈ Set.Icc (a k - 3 * δ) (b k + 3 * δ)}
        have hW_sub_KW : W ⊆ K_W := fun _ hx k ↦ Ioo_subset_Icc_self (hx k)
        have hKW_comp : IsCompact K_W :=
          isCompact_Icc_box_of_le _ _ fun k ↦ by linarith [hab k]
        exact ⟨U, W, δ, hδ_pos, isOpenBox_Ioo _ _, isOpenBox_Ioo _ _,
          fun x hx k ↦ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩,
          fun x hx k ↦ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩, hthick,
          (closure_minimal hW_sub_KW hKW_comp.isClosed).trans fun x hx k ↦
            hε_sub k ⟨by linarith [Finset.inf'_le ε (mem_univ k), (hx k).1],
              by linarith [Finset.inf'_le ε (mem_univ k), (hx k).2]⟩,
          fun _ ↦ hKW_comp.isBounded.subset hW_sub_KW⟩

private lemma exists_lower_point_below_bounded {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_bdd : Bornology.IsBounded S) :
    ∃ p₀ : EuclideanSpace ℝ (Fin N), ∀ x ∈ S, p₀ ≤ x := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨R, hR⟩ := hS_bdd.subset_ball 0
    refine ⟨WithLp.toLp 2 (fun _ ↦ -R), fun x hx k ↦ ?_⟩
    change -R ≤ x k
    have hk := PiLp.norm_apply_le x k; rw [Real.norm_eq_abs] at hk
    have hball : dist x 0 < R := hR hx; rw [dist_zero_right] at hball
    linarith [(abs_lt.mp (hk.trans_lt hball)).1]

private lemma norm_sq_sub_strongConvexOn {N : ℕ} (p₀ : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    StrongConvexOn univ (2 * ε) (fun x : EuclideanSpace ℝ (Fin N) ↦ ε * ‖x - p₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ε * ‖x - p₀‖ ^ 2 - (2 * ε) / 2 * ‖x‖ ^ 2) =
      fun x ↦ ε * (-2 * ⟪x, p₀⟫_ℝ + ‖p₀‖ ^ 2) by ext x; rw [norm_sub_sq_real]; ring_nf]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  linear_combination -ε * ‖p₀‖ ^ 2 * hab

private lemma norm_sq_sub_isTwoBoxMonotoneOn {N : ℕ} (p₀ : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsTwoBoxMonotoneOn univ (fun x : EuclideanSpace ℝ (Fin N) ↦ ε * ‖x - p₀‖ ^ 2) := by
  refine isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj _ _ _ ↦ ?_
  simp only [twoBoxIncrement_def, sum_twoBoxUpdate_sq_sub u p₀ hij.ne]; ring_nf; exact le_rfl

private lemma norm_sq_sub_monotoneOn {N : ℕ} (p₀ : EuclideanSpace ℝ (Fin N))
    {S : Set (EuclideanSpace ℝ (Fin N))} (hp₀ : ∀ x ∈ S, p₀ ≤ x) {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ε * ‖x - p₀‖ ^ 2) S := by
  intro x hx y _ hxy
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hp₀ x hx k)) (sub_le_sub_right (hxy k) (p₀ k)) 2

private lemma convexOn_strong_add_norm_sq {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (hΦ : ConvexOn ℝ C Φ) (p₀ : EuclideanSpace ℝ (Fin N))
    {ε : ℝ} :
    StrongConvexOn C (2 * ε) (fun x ↦ Φ x + ε * ‖x - p₀‖ ^ 2) := by
  have h1 : StrongConvexOn C 0 Φ := strongConvexOn_zero.mpr hΦ
  have h2 : StrongConvexOn C (2 * ε) (fun x ↦ ε * ‖x - p₀‖ ^ 2) :=
    ⟨hΦ.1, fun x _ y _ a b ha hb hab ↦
      (norm_sq_sub_strongConvexOn p₀ ε).2 (mem_univ x) (mem_univ y) ha hb hab⟩
  have hadd := UniformConvexOn.add h1 h2
  refine ⟨hadd.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [Pi.add_apply, zero_div, zero_mul, zero_add] using hadd.2 hx hy ha hb hab

private lemma isTwoBoxMonotoneOn_add {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsTwoBoxMonotoneOn C f)
    (hg : IsTwoBoxMonotoneOn C g) : IsTwoBoxMonotoneOn C (fun x ↦ f x + g x) := by
  refine isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ ?_
  have hf_inc := isTwoBoxMonotoneOn_def C f |>.mp hf i j hij u vi wi vj wj hvi hvj hB
  have hg_inc := isTwoBoxMonotoneOn_def C g |>.mp hg i j hij u vi wi vj wj hvi hvj hB
  simp only [twoBoxIncrement_def] at hf_inc hg_inc ⊢; linarith

private lemma mollifier_strongConvexOn {N : ℕ} {U W : Set (EuclideanSpace ℝ (Fin N))}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {m : ℝ}
    (hψ_loc : LocallyIntegrable ψ volume)
    (hψ_sc : StrongConvexOn W m ψ) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    (hU_conv : Convex ℝ U)
    (hUW : ∀ x ∈ U, ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ W) :
    StrongConvexOn U m
      (ρ.normed (volume : Measure (EuclideanSpace ℝ (Fin N))) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv : ConvolutionExists (ρ.normed μ) ψ (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hψ_loc
  have hi : ∀ z, Integrable (fun t ↦ ρ.normed μ t * ψ (z - t)) μ := fun z ↦ by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hconv z).integrable
  have hi_c : Integrable (fun t ↦ ρ.normed μ t * (m / 2 * a * b * ‖x - y‖ ^ 2)) μ :=
    (ρ.integrable_normed (μ := μ)).mul_const _
  let gr : EuclideanSpace ℝ (Fin N) → ℝ := fun t ↦
    a * (ρ.normed μ t * ψ (x - t)) + b * (ρ.normed μ t * ψ (y - t)) -
      ρ.normed μ t * (m / 2 * a * b * ‖x - y‖ ^ 2)
  have hgr_int_eq : ∫ t, gr t ∂μ =
      a • ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) x) +
        b • ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) y) -
        m / 2 * a * b * ‖x - y‖ ^ 2 := by
    have hsub := integral_sub (Integrable.add ((hi x).const_mul a) ((hi y).const_mul b)) hi_c
    have hadd := integral_add ((hi x).const_mul a) ((hi y).const_mul b)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    change ∫ t, (a * (ρ.normed μ t * ψ (x - t)) + b * (ρ.normed μ t * ψ (y - t)) -
        ρ.normed μ t * (m / 2 * a * b * ‖x - y‖ ^ 2)) ∂μ = _
    rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_mul_const,
      ρ.integral_normed, one_mul]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hle_int : ∫ t, ρ.normed μ t * ψ ((a • x + b • y) - t) ∂μ ≤ ∫ t, gr t ∂μ := by
    refine integral_mono (hi (a • x + b • y))
      (Integrable.sub (Integrable.add ((hi x).const_mul a) ((hi y).const_mul b)) hi_c) fun t ↦ ?_
    by_cases ht : ρ.normed μ t = 0
    · simp [gr, ht]
    · have ht_supp : t ∈ tsupport (ρ.normed μ) := subset_tsupport _ (Function.mem_support.mpr ht)
      have hsc := hψ_sc.2 (hUW x hx t ht_supp) (hUW y hy t ht_supp) ha hb hab
      have hcomb : (a • x + b • y) - t = a • (x - t) + b • (y - t) := by
        calc (a • x + b • y) - t = (a • x + b • y) - (a + b) • t := by rw [hab, one_smul]
          _ = a • (x - t) + b • (y - t) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [← hcomb, show (x - t) - (y - t) = x - y by abel] at hsc
      simp only [smul_eq_mul] at hsc
      have hprod := mul_le_mul_of_nonneg_left hsc (ρ.nonneg_normed (μ := μ) t)
      dsimp only [gr]; linarith
  change (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) (a • x + b • y) ≤ _
  rw [show (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) (a • x + b • y) =
      ∫ t, ρ.normed μ t * ψ ((a • x + b • y) - t) ∂μ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]]
  have hfin := hle_int.trans_eq hgr_int_eq
  simp only [smul_eq_mul] at hfin ⊢; linarith

private lemma mollifier_isTwoBoxMonotoneOn {N : ℕ} {U W : Set (EuclideanSpace ℝ (Fin N))}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_loc : LocallyIntegrable ψ volume)
    (hψ_2box : IsTwoBoxMonotoneOn W ψ) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    (hUW : ∀ x ∈ U, ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ W) :
    IsTwoBoxMonotoneOn U
      (ρ.normed (volume : Measure (EuclideanSpace ℝ (Fin N))) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  refine isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ ?_
  have hconv : ConvolutionExists (ρ.normed μ) ψ (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hψ_loc
  have hi : ∀ a b : ℝ, Integrable (fun t ↦ ρ.normed μ t * ψ (twoBoxUpdate u i j a b - t)) μ :=
    fun a b ↦ by simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (hconv (twoBoxUpdate u i j a b)).integrable
  have hshift : ∀ (t : EuclideanSpace ℝ (Fin N)) (a b : ℝ),
      twoBoxUpdate u i j a b - t = twoBoxUpdate (u - t) i j (a - t i) (b - t j) := by
    intro t a b; ext k; simp only [twoBoxUpdate_apply, PiLp.sub_apply]
    split_ifs with hkj hki <;> [subst hkj; subst hki; skip] <;> rfl
  have hEq : twoBoxIncrement (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ)
      u i j vi wi vj wj =
      ∫ t, ρ.normed μ t *
        twoBoxIncrement ψ (u - t) i j (vi - t i) (wi - t i) (vj - t j) (wj - t j) ∂μ := by
    simp only [twoBoxIncrement_def, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have h1 := integral_sub (hi vi vj) (hi vi wj)
    have h2 := integral_sub (hi wi vj) (hi wi wj)
    have h3 := integral_sub ((hi vi vj).sub (hi vi wj)) ((hi wi vj).sub (hi wi wj))
    dsimp only [Pi.sub_apply] at h1 h2 h3
    have h4 : ∫ t, ρ.normed μ t *
        (ψ (twoBoxUpdate (u - t) i j (vi - t i) (vj - t j)) -
          ψ (twoBoxUpdate (u - t) i j (vi - t i) (wj - t j)) -
          ψ (twoBoxUpdate (u - t) i j (wi - t i) (vj - t j)) +
          ψ (twoBoxUpdate (u - t) i j (wi - t i) (wj - t j))) ∂μ =
        ∫ t, ((ρ.normed μ t * ψ (twoBoxUpdate u i j vi vj - t) -
          ρ.normed μ t * ψ (twoBoxUpdate u i j vi wj - t)) -
          (ρ.normed μ t * ψ (twoBoxUpdate u i j wi vj - t) -
          ρ.normed μ t * ψ (twoBoxUpdate u i j wi wj - t))) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only; rw [hshift t vi vj, hshift t vi wj, hshift t wi vj, hshift t wi wj]; ring)
    linarith [h1, h2, h3, h4]
  change 0 ≤ twoBoxIncrement (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) u i j vi wi vj wj
  rw [hEq]
  refine integral_nonneg fun t ↦ ?_
  by_cases ht : ρ.normed μ t = 0
  · simp [ht]
  · have ht_supp : t ∈ tsupport (ρ.normed μ) := subset_tsupport _ (Function.mem_support.mpr ht)
    have hBt : ∀ ti ∈ Set.Icc (vi - t i) (wi - t i), ∀ tj ∈ Set.Icc (vj - t j) (wj - t j),
        twoBoxUpdate (u - t) i j ti tj ∈ W := fun ti hti tj htj ↦ by
      rw [show twoBoxUpdate (u - t) i j ti tj =
          twoBoxUpdate u i j (ti + t i) (tj + t j) - t by
        rw [hshift t (ti + t i) (tj + t j), add_sub_cancel_right, add_sub_cancel_right]]
      exact hUW _ (hB (ti + t i) ⟨by linarith [hti.1], by linarith [hti.2]⟩
        (tj + t j) ⟨by linarith [htj.1], by linarith [htj.2]⟩) t ht_supp
    exact mul_nonneg (ρ.nonneg_normed (μ := μ) t)
      (isTwoBoxMonotoneOn_def W ψ |>.mp hψ_2box i j hij (u - t) (vi - t i) (wi - t i)
        (vj - t j) (wj - t j) (by linarith) (by linarith) hBt)

private lemma mollifier_monotoneOn {N : ℕ} {U W : Set (EuclideanSpace ℝ (Fin N))}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_loc : LocallyIntegrable ψ volume)
    (hψ_mono : MonotoneOn ψ W) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    (hUW : ∀ x ∈ U, ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ W) :
    MonotoneOn
      (ρ.normed (volume : Measure (EuclideanSpace ℝ (Fin N))) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) U := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  intro x hx y hy hxy
  have hconv : ConvolutionExists (ρ.normed μ) ψ (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hψ_loc
  change (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) x ≤
    (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) y
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine integral_mono
    (by simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hconv x).integrable)
    (by simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hconv y).integrable)
    fun t ↦ ?_
  by_cases ht : ρ.normed μ t = 0
  · simp [ht]
  · have ht_supp : t ∈ tsupport (ρ.normed μ) := subset_tsupport _ (Function.mem_support.mpr ht)
    exact mul_le_mul_of_nonneg_left
      (hψ_mono (hUW x hx t ht_supp) (hUW y hy t ht_supp) (sub_le_sub_right hxy t))
      (ρ.nonneg_normed (μ := μ) t)

private lemma locallyIntegrable_indicator_of_isCompact_closure {N : ℕ}
    {W C : Set (EuclideanSpace ℝ (Fin N))} (hW_open : IsOpen W)
    (hW_cl : closure W ⊆ C) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : ContinuousOn g C) :
    LocallyIntegrable (W.indicator g) volume := by
  refine locallyIntegrable_iff.mpr fun S hS_comp ↦ ?_
  have hint_SW : IntegrableOn g (S ∩ W) volume :=
    ((hg_cont.mono (inter_subset_right.trans hW_cl)).integrableOn_compact
      (hS_comp.inter_right isClosed_closure)).mono_set (inter_subset_inter_right S subset_closure)
  have hint_ind : IntegrableOn (S.indicator (W.indicator g)) (S ∩ W) volume :=
    hint_SW.congr_fun (fun _ hx ↦ by rw [indicator_of_mem hx.1, indicator_of_mem hx.2])
      (hS_comp.measurableSet.inter hW_open.measurableSet)
  refine (integrable_indicator_iff hS_comp.measurableSet).mp
    ((integrableOn_iff_integrable_of_support_subset ?_).mp hint_ind)
  intro x hx; rw [Function.mem_support] at hx
  have hxS : x ∈ S := by by_contra h1; exact hx (indicator_of_notMem h1 _)
  refine ⟨hxS, ?_⟩
  by_contra h2; rw [indicator_of_mem hxS, indicator_of_notMem h2] at hx; exact hx rfl

private lemma tendstoUniformlyOn_eps_norm_sq {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (p₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hKR : K ⊆ Metric.ball 0 R) :
    TendstoUniformlyOn (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin N)) ↦
      (1 / (2 * ((n : ℝ) + 1))) * ‖x - p₀‖ ^ 2) 0 atTop K := by
  let eps : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
  have hbound : ∀ x ∈ K, ‖x - p₀‖ ^ 2 ≤ (R + ‖p₀‖) ^ 2 := fun x hxK ↦ by
    have hx_norm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hKR hxK
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le x p₀).trans (add_le_add hx_norm.le le_rfl)) 2
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let C₀ : ℝ := (R + ‖p₀‖) ^ 2 + 1
  have hC₀ : 0 < C₀ := by positivity
  have heps_tendsto : Tendsto eps atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((2 : ℝ)⁻¹ * 0)) :=
      tendsto_const_nhds.mul h1
    rw [mul_zero] at h2; exact h2.congr fun n ↦ by dsimp only [eps]; field_simp
  filter_upwards [heps_tendsto.eventually (gt_mem_nhds (div_pos hη hC₀))] with n hn x hxK
  simp only [Pi.zero_apply, dist_zero_left]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  have h1 : eps n * ‖x - p₀‖ ^ 2 ≤ eps n * C₀ :=
    mul_le_mul_of_nonneg_left ((hbound x hxK).trans (by dsimp only [C₀]; linarith))
      (by dsimp only [eps]; positivity)
  have h2 : eps n * C₀ < η := by rwa [← lt_div_iff₀ hC₀]
  exact h1.trans_lt h2

private lemma approx_twoBoxMonotone_convexOn_aux {N : ℕ}
    {C K : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) (hK : IsCompactBox K)
    (hKC : K ⊆ C) {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (Φseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (αseq : ℕ → ℝ),
      IsOpenBox U ∧ K ⊆ U ∧ U ⊆ C ∧ (∀ n, 0 < αseq n) ∧
      (∀ n, ContDiff ℝ ∞ (Φseq n)) ∧ (∀ n, StrongConvexOn U (αseq n) (Φseq n)) ∧
      (∀ n, IsIsotoneDerivOn (Φseq n) U) ∧ TendstoUniformlyOn Φseq Φ atTop K ∧
      (MonotoneOn Φ C → ∀ n, MonotoneOn (Φseq n) U) := by
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · subst hK_empty
    exact ⟨∅, fun n x ↦ (1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2, fun n ↦ 2 / ((n : ℝ) + 1),
      isOpenBox_empty N, Subset.rfl, empty_subset _, fun n ↦ by positivity,
      fun _ ↦ contDiff_const.mul (contDiff_norm_sq ℝ),
      fun _ ↦ ⟨convex_empty, fun _ hx ↦ False.elim hx⟩,
      fun _ ↦ isIsotoneDerivOn_def _ _ |>.mpr fun _ hx ↦ False.elim hx,
      tendstoUniformlyOn_empty, fun _ _ _ hx ↦ False.elim hx⟩
  · obtain ⟨U, W, δ, hδ_pos, hU_box, hW_box, hKU, hUW, hthick, hW_cl, hW_bdd⟩ :=
      openBox_shrink_buffer hC hK hKC
    have hW_bounded : Bornology.IsBounded W := hW_bdd hK_ne
    obtain ⟨p₀, hp₀⟩ := exists_lower_point_below_bounded hW_bounded
    have hW_sub_C : W ⊆ C := subset_closure.trans hW_cl
    have hΦ_cont : ContinuousOn Φ C := hconv.continuousOn hC.isOpen
    have hΦ_loc : LocallyIntegrable (W.indicator Φ) volume :=
      locallyIntegrable_indicator_of_isCompact_closure hW_box.isOpen hW_cl hΦ_cont
    have hΦ_sc0 : StrongConvexOn W 0 (W.indicator Φ) := by
      rw [strongConvexOn_zero]
      exact (hconv.subset hW_sub_C hW_box.convex).congr fun _ hx ↦ (indicator_of_mem hx Φ).symm
    have hΦ_2boxW : IsTwoBoxMonotoneOn W (W.indicator Φ) :=
      isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ by
        have h0 := isTwoBoxMonotoneOn_def C Φ |>.mp h2box i j hij u vi wi vj wj hvi hvj
          fun ti hti tj htj ↦ hW_sub_C (hB ti hti tj htj)
        simpa only [twoBoxIncrement_def,
          indicator_of_mem (hB vi (left_mem_Icc.mpr hvi.le) vj (left_mem_Icc.mpr hvj.le)) Φ,
          indicator_of_mem (hB vi (left_mem_Icc.mpr hvi.le) wj (right_mem_Icc.mpr hvj.le)) Φ,
          indicator_of_mem (hB wi (right_mem_Icc.mpr hvi.le) vj (left_mem_Icc.mpr hvj.le)) Φ,
          indicator_of_mem (hB wi (right_mem_Icc.mpr hvi.le) wj (right_mem_Icc.mpr hvj.le)) Φ]
          using h0
    let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ContDiffBump.shrinking hδ_pos
    have hUW_supp : ∀ n : ℕ, ∀ x ∈ U,
        ∀ y ∈ tsupport ((ρ n).normed (volume : Measure (EuclideanSpace ℝ (Fin N)))),
        x - y ∈ W := fun n x hxU y hy_supp ↦ by
      rw [(ρ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hy_supp
      have hrOut_le : (ρ n).rOut ≤ δ := by
        dsimp only [ρ]; rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ_pos.le (by linarith)
      exact hthick (Metric.mem_thickening_iff.mpr ⟨x, hxU, by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith⟩)
    let eps : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
    let convΦ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun n ↦ (ρ n).normed (volume : Measure (EuclideanSpace ℝ (Fin N))) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (W.indicator Φ)
    let Φseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ convΦ n x + eps n * ‖x - p₀‖ ^ 2
    have hcd_all : ∀ n, ContDiff ℝ ∞ (Φseq n) := fun n ↦
      ((ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ n).contDiff_normed hΦ_loc).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
    have hsc_all : ∀ n, StrongConvexOn U (2 * eps n) (Φseq n) := fun n ↦ by
      have hconv_sc := mollifier_strongConvexOn hΦ_loc hΦ_sc0 (ρ n) hU_box.convex
        (hUW_supp n)
      rw [strongConvexOn_zero] at hconv_sc
      exact convexOn_strong_add_norm_sq hconv_sc p₀
    refine ⟨U, Φseq, fun n ↦ 2 * eps n, hU_box, hKU, hUW.trans hW_sub_C,
      fun n ↦ by dsimp only [eps]; positivity, hcd_all, hsc_all, fun n ↦ ?_, ?_, fun hmono n ↦ ?_⟩
    · exact (isIsotoneDerivOn_iff_isTwoBoxMonotoneOn hU_box
        ((hcd_all n).of_le (by simp)).contDiffOn
        ((hsc_all n).convexOn (fun r ↦ by dsimp only [eps]; positivity))).mpr
        (isTwoBoxMonotoneOn_add (mollifier_isTwoBoxMonotoneOn hΦ_loc hΦ_2boxW (ρ n) (hUW_supp n))
          ((norm_sq_sub_isTwoBoxMonotoneOn p₀ (eps n)).mono (subset_univ _)))
    · have hthick_K : Metric.thickening δ K ⊆ W := fun x hx ↦ by
        obtain ⟨y, hyK, hdist⟩ := Metric.mem_thickening_iff.mp hx
        exact hthick (Metric.mem_thickening_iff.mpr ⟨y, hKU hyK, hdist.trans (by linarith)⟩)
      have hcomp : IsCompact (closure (Metric.thickening δ K)) :=
        (hK.isCompact.isBounded.thickening).isCompact_closure
      have hthick_uc : UniformContinuousOn (W.indicator Φ) (Metric.thickening δ K) :=
        ((hcomp.uniformContinuousOn_of_continuous
          (hΦ_cont.mono ((closure_mono hthick_K).trans hW_cl))).mono subset_closure).congr
          fun _ hx ↦ (indicator_of_mem (hthick_K hx) Φ).symm
      have hconv_tendsto_Φ : TendstoUniformlyOn convΦ Φ atTop K :=
        (ContDiffBump.tendstoUniformlyOn_normed_convolution
          (ContDiffBump.tendsto_rOut_shrinking hδ_pos) hδ_pos hthick_uc
          hΦ_loc.aestronglyMeasurable).congr_right fun _ hxK ↦
            indicator_of_mem (hUW (hKU hxK)) Φ
      obtain ⟨R, hR⟩ := hW_bounded.subset_ball 0
      have hsum_tend := hconv_tendsto_Φ.add
        (tendstoUniformlyOn_eps_norm_sq p₀ ((hKU.trans hUW).trans hR))
      exact (hsum_tend.congr_right fun _ _ ↦ add_zero _).congr
        (Eventually.of_forall fun _ _ _ ↦ rfl)
    · have hΦ_monoW : MonotoneOn (W.indicator Φ) W := fun x hx y hy hxy ↦ by
        rw [indicator_of_mem hx, indicator_of_mem hy]; exact hmono (hW_sub_C hx) (hW_sub_C hy) hxy
      exact (mollifier_monotoneOn hΦ_loc hΦ_monoW (ρ n) (hUW_supp n)).add
        (norm_sq_sub_monotoneOn p₀ (fun x hx ↦ hp₀ x (hUW hx)) (by dsimp only [eps]; positivity))

/-- **Smooth strongly convex approximation of `2`-box monotone convex functions**: for every open
box `C ⊆ ℝ^N`, compact box `K ⊆ C`, and `2`-box monotone convex function `Φ : C → ℝ`, there exist
an open box `U` (`K ⊆ U ⊆ C`), a sequence `Φseq` of `C^∞` functions, and constants `αseq n > 0`
such that each `Φseq n` is `αseq n`-strongly convex on `U` with isotone differential on `U`, and
`Φseq` converges uniformly to `Φ` on `K`. -/
theorem approx_twoBoxMonotone_convexOn {N : ℕ}
    {C K : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) (hK : IsCompactBox K)
    (hKC : K ⊆ C) {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (Φseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (αseq : ℕ → ℝ),
      IsOpenBox U ∧ K ⊆ U ∧ U ⊆ C ∧ (∀ n, 0 < αseq n) ∧
      (∀ n, ContDiff ℝ ∞ (Φseq n)) ∧ (∀ n, StrongConvexOn U (αseq n) (Φseq n)) ∧
      (∀ n, IsIsotoneDerivOn (Φseq n) U) ∧ TendstoUniformlyOn Φseq Φ atTop K := by
  obtain ⟨U, Φseq, αseq, hU, hKU, hUC, hα, hcd, hsc, hiso, htend, _⟩ :=
    approx_twoBoxMonotone_convexOn_aux hC hK hKC hconv h2box
  exact ⟨U, Φseq, αseq, hU, hKU, hUC, hα, hcd, hsc, hiso, htend⟩

/-- **Monotone smooth strongly convex approximation on a general open box**: when `Φ` is
additionally monotone on `C`, the smooth strongly convex approximants `Φseq n` can simultaneously
be chosen monotone on `U` (and hence on `K`). -/
theorem approx_twoBoxMonotone_convexOn_monotoneOn {N : ℕ}
    {C K : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) (hK : IsCompactBox K)
    (hKC : K ⊆ C) {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) (hmono : MonotoneOn Φ C) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (Φseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (αseq : ℕ → ℝ),
      IsOpenBox U ∧ K ⊆ U ∧ U ⊆ C ∧ (∀ n, 0 < αseq n) ∧
      (∀ n, ContDiff ℝ ∞ (Φseq n)) ∧ (∀ n, StrongConvexOn U (αseq n) (Φseq n)) ∧
      (∀ n, IsIsotoneDerivOn (Φseq n) U) ∧ (∀ n, MonotoneOn (Φseq n) U) ∧
      TendstoUniformlyOn Φseq Φ atTop K := by
  obtain ⟨U, Φseq, αseq, hU, hKU, hUC, hα, hcd, hsc, hiso, htend, hmono_fn⟩ :=
    approx_twoBoxMonotone_convexOn_aux hC hK hKC hconv h2box
  exact ⟨U, Φseq, αseq, hU, hKU, hUC, hα, hcd, hsc, hiso, hmono_fn hmono, htend⟩

/-- **Monotone smooth strongly convex approximation on positive-orthant open boxes**:
specialization of `approx_twoBoxMonotone_convexOn_monotoneOn` to an open box `C ⊆ (0, ∞)^N`
preserving `U ⊆ (0, ∞)^N`. -/
theorem approx_twoBoxMonotone_convexOn_monotoneOn_of_subset_posOrthant {N : ℕ}
    {C K : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) (hC_pos : C ⊆ posOrthant N)
    (hK : IsCompactBox K) (hKC : K ⊆ C) {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hconv : ConvexOn ℝ C Φ) (h2box : IsTwoBoxMonotoneOn C Φ) (hmono : MonotoneOn Φ C) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (Φseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (αseq : ℕ → ℝ),
      IsOpenBox U ∧ K ⊆ U ∧ U ⊆ C ∧ U ⊆ posOrthant N ∧ (∀ n, 0 < αseq n) ∧
      (∀ n, ContDiff ℝ ∞ (Φseq n)) ∧ (∀ n, StrongConvexOn U (αseq n) (Φseq n)) ∧
      (∀ n, IsIsotoneDerivOn (Φseq n) U) ∧ (∀ n, MonotoneOn (Φseq n) U) ∧
      TendstoUniformlyOn Φseq Φ atTop K := by
  obtain ⟨U, Φseq, αseq, hU, hKU, hUC, hα, hcd, hsc, hiso, hmono_U, htend⟩ :=
    approx_twoBoxMonotone_convexOn_monotoneOn hC hK hKC hconv h2box hmono
  exact ⟨U, Φseq, αseq, hU, hKU, hUC, hUC.trans hC_pos, hα, hcd, hsc, hiso, hmono_U, htend⟩

end MollifierApproximation

end Papers.arxiv_2104_11605

end
