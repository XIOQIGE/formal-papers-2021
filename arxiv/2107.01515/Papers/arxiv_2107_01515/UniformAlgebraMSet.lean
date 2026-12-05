/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamu Hatori, "The Mazur–Ulam property for
   uniform algebras", arXiv:2107.01515, https://arxiv.org/abs/2107.01515, DOI:
   https://doi.org/10.4064/sm210703-11-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01515.UniformAlgebra

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Uniform Algebras: Identification of `M_{\delta_x, \alpha}` Slices

This module formalizes the identification of the distance-defined slice `M_{\delta_x, \alpha}`
with the sphere slice `F_{\delta_x, \alpha}` at Choquet boundary points of a uniform algebra in
Osamu Hatori's *The Mazur–Ulam property for uniform algebras* (`arXiv:2107.01515`, `main.tex:871`).

## Main declarations

* `Papers.arxiv_2107_01515.uniformAlgebra_complexMSet_eq`: identification of
  `M_{\delta_x, \alpha}` with `F_{\delta_x, \alpha}` for every `x \in \mathrm{Ch}(A)` and
  `|\alpha| \le 1` (`main.tex:871`).

## Source correspondence

* Section 4 (`main.tex:871`, `Theorem \ref{main}` step): `uniformAlgebra_complexMSet_eq`.

## Formalization notes

None for the uniform-algebra sections.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2107_01515

section ComplexMSet

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma dyadic_summable : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) = fun n ↦ 2⁻¹ * (1 / 2 : ℝ) ^ n := by
    ext n; rw [pow_succ', one_div]
  rw [h]; exact summable_geometric_two.mul_left 2⁻¹

private lemma dyadic_tsum : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) = fun n ↦ 2⁻¹ * (1 / 2 : ℝ) ^ n := by
    ext n; rw [pow_succ', one_div]
  rw [h, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma complexMSet_subset_complexFaceAt
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    (x : X) (α : ℂ) :
    complexMSet (evalDualA A hA x) α ⊆ complexFaceAt (evalDualA A hA x) α := by
  let p := evalDualA A hA x
  let θ := complexUnitDir α
  have hθ_norm : ‖θ‖ = 1 := norm_complexUnitDir α
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (hθ_norm.symm ▸ one_ne_zero)
  have hα_eq : ((‖α‖ : ℂ)) * θ = α := by
    by_cases hα : α = 0
    · simp [hα]
    · dsimp [θ]; rw [complexUnitDir_of_ne_zero hα]
      exact mul_div_cancel₀ α (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))
  have hne_face : ∀ μ : ℂ, ‖μ‖ = 1 → (complexFaceAt p μ).Nonempty := fun μ hμ ↦ by
    refine ⟨μ • (1 : A), (mem_complexFaceAt_iff).mpr ⟨?_, by simp [p]⟩⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, hμ, one_mul]
    exact norm_one_uniformAlgebra A hA
  intro f hf
  rw [mem_complexMSet_iff] at hf
  rw [mem_complexFaceAt_iff]
  refine ⟨hf.1, ?_⟩
  have hdist : ∀ (μ : ℂ) (r : ℝ), ‖μ‖ = 1 → infDist f (complexFaceAt p μ) ≤ r → ‖p f - μ‖ ≤ r :=
    fun μ r hμ hinf ↦ by
      refine ((le_infDist (hne_face μ hμ)).mpr fun b hb ↦ ?_).trans hinf
      rw [mem_complexFaceAt_iff] at hb
      calc ‖p f - μ‖ = ‖p (f - b)‖ := by rw [map_sub, hb.2]
        _ ≤ ‖p‖ * ‖f - b‖ := p.le_opNorm _
        _ ≤ 1 * ‖f - b‖ := mul_le_mul_of_nonneg_right (norm_evalDualA_le_one A hA x) (norm_nonneg _)
        _ = dist f b := by rw [one_mul, dist_eq_norm]
  have hdist_pos : ‖p f - θ‖ ≤ 1 - ‖α‖ := hdist θ (1 - ‖α‖) hθ_norm hf.2.1
  have hdist_neg : ‖p f + θ‖ ≤ 1 + ‖α‖ := by
    simpa [sub_neg_eq_add] using hdist (-θ) (1 + ‖α‖) (by rw [norm_neg, hθ_norm]) hf.2.2
  let w : ℂ := p f * θ⁻¹
  have hw_pos : ‖w - 1‖ ≤ 1 - ‖α‖ := by
    have heq : w - 1 = (p f - θ) * θ⁻¹ := by dsimp [w]; rw [sub_mul, mul_inv_cancel₀ hθ_ne]
    rwa [heq, norm_mul, norm_inv, hθ_norm, inv_one, mul_one]
  have hw_neg : ‖w + 1‖ ≤ 1 + ‖α‖ := by
    have heq : w + 1 = (p f + θ) * θ⁻¹ := by dsimp [w]; rw [add_mul, mul_inv_cancel₀ hθ_ne]
    rwa [heq, norm_mul, norm_inv, hθ_norm, inv_one, mul_one]
  have hw_re_ge : ‖α‖ ≤ w.re := by
    have h1 : 1 - w.re ≤ ‖w - 1‖ := by
      calc 1 - w.re = (1 - w).re := by simp
        _ ≤ ‖1 - w‖ := Complex.re_le_norm _
        _ = ‖w - 1‖ := norm_sub_rev _ _
    linarith
  have hw_re_le : w.re ≤ ‖α‖ := by
    have h1 : 1 + w.re ≤ ‖w + 1‖ := by
      calc 1 + w.re = (w + 1).re := by simp [add_comm]
        _ ≤ ‖w + 1‖ := Complex.re_le_norm _
    linarith
  have hw_re : w.re = ‖α‖ := le_antisymm hw_re_le hw_re_ge
  have hw_im : w.im = 0 := by
    have hsq : ‖w - 1‖ ^ 2 ≤ (1 - ‖α‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_pos 2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, hw_re] at hsq
    nlinarith [sq_nonneg w.im]
  have hw_eq : w = (‖α‖ : ℂ) := Complex.ext hw_re (by simp [hw_im])
  calc
    p f = w * θ := by dsimp [w]; rw [mul_assoc, inv_mul_cancel₀ hθ_ne, mul_one]
    _ = (‖α‖ : ℂ) * θ := by rw [hw_eq]
    _ = α := hα_eq

private lemma line_convex_bound {s : ℝ} (hs : |s| < 1) {w : ℂ}
    (hw : w ∈ closedBall (1 / 2 : ℂ) (1 / 2)) :
    ‖(1 - w) * (s : ℂ) + w‖ ≤ 1 := by
  let z : ℂ := w - 1 / 2
  have hz : ‖z‖ ≤ 1 / 2 := by simpa [z, mem_closedBall, dist_eq_norm] using hw
  have hid : (1 - w) * (s : ℂ) + w = ((1 + s) / 2 : ℝ) + ((1 - s) : ℝ) * z := by
    dsimp [z]; push_cast; ring
  have h1s : 0 ≤ (1 + s) / 2 := by linarith [(abs_lt.mp hs).1]
  have h2s : 0 ≤ 1 - s := by linarith [(abs_lt.mp hs).2]
  rw [hid]
  calc
    ‖(((1 + s) / 2 : ℝ) : ℂ) + (((1 - s : ℝ) : ℂ) * z)‖
        ≤ ‖(((1 + s) / 2 : ℝ) : ℂ)‖ + ‖(((1 - s : ℝ) : ℂ) * z)‖ := norm_add_le _ _
    _ = (1 + s) / 2 + (1 - s) * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1s,
          Real.norm_of_nonneg h2s]
    _ ≤ (1 + s) / 2 + (1 - s) * (1 / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz h2s)
    _ = 1 := by ring

private lemma inv_one_add_peaking
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    {x : X} (hx_sb : x ∈ A.strongBoundary) {K : Set X} (hK_closed : IsClosed K) (hxK : x ∉ K)
    {M : ℝ} (hM_pos : 0 < M) :
    ∃ u : A, A.toContinuousMap u x = 1 ∧
      (∀ y : X, A.toContinuousMap u y ∈ closedBall (1 / 2 : ℂ) (1 / 2)) ∧
      (∀ y : X, ‖A.toContinuousMap u y‖ ≤ 1) ∧
      (∀ y ∈ K, ‖A.toContinuousMap u y‖ ≤ (1 + M / 2)⁻¹) := by
  obtain ⟨v, hvx, hv_norm, hv_out⟩ := (A.mem_strongBoundary_iff x).mp hx_sb Kᶜ
    (hK_closed.isOpen_compl.mem_nhds hxK) (1 / 2) (by norm_num)
  have hv_normA : ‖v‖ = 1 := (hA v).trans hv_norm
  let t : A := ((M / (1 + M) : ℝ) : ℂ) • v
  have ht_norm : ‖t‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hv_normA, mul_one,
      div_lt_one (by positivity)]
    linarith
  let wUnit : Aˣ := Units.oneSub t ht_norm
  let u : A := (((1 + M)⁻¹ : ℝ) : ℂ) • (wUnit⁻¹ : Aˣ).1
  have h1M : (1 + M : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + M : ℝ) ≠ 0)
  have hu_inv : ((1 : A) + (M : ℂ) • ((1 : A) - v)) * u = 1 := by
    have hfac : (1 : A) + (M : ℂ) • ((1 : A) - v) = ((1 + M : ℝ) : ℂ) • (wUnit : A) := by
      apply A.toContinuousMap_injective; ext y
      simp only [wUnit, Units.val_oneSub, t, map_add, map_sub, map_one, map_smul,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      push_cast; field_simp [h1M]; ring
    rw [hfac, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv]
    have hc : ((1 + M : ℝ) : ℂ) * (((1 + M)⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [h1M]
    rw [hc, one_smul]
  have hu_eval : ∀ y : X,
      A.toContinuousMap u y = (1 + (M : ℂ) * (1 - A.toContinuousMap v y))⁻¹ := fun y ↦ by
    have hmul := congrArg (fun a : A ↦ A.toContinuousMap a y) hu_inv
    simp only [map_mul, map_add, map_one, map_smul, map_sub, ContinuousMap.mul_apply,
      ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, smul_eq_mul] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hu_ball : ∀ y : X, A.toContinuousMap u y ∈ closedBall (1 / 2 : ℂ) (1 / 2) := fun y ↦ by
    rw [hu_eval y, mem_closedBall, dist_eq_norm]
    set z : ℂ := A.toContinuousMap v y
    set ζ : ℂ := 1 + (M : ℂ) * (1 - z)
    have hz_norm : ‖z‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm (A.toContinuousMap v) y).trans_eq hv_norm
    have hζ_re : 1 ≤ ζ.re := by
      dsimp [ζ]
      simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
      nlinarith [Complex.re_le_norm z]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ_re; linarith
    have h2mζ : ‖2 - ζ‖ ≤ ‖ζ‖ := by
      have hsq : ‖2 - ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, show (2 : ℂ).re = 2 by rfl,
          show (2 : ℂ).im = 0 by rfl, zero_sub]
        nlinarith
      nlinarith [norm_nonneg (2 - ζ), norm_nonneg ζ]
    rw [show ζ⁻¹ - 1 / 2 = (2 - ζ) / (2 * ζ) by field_simp [hζ_ne],
      norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc ‖2 - ζ‖ / (2 * ‖ζ‖) ≤ ‖ζ‖ / (2 * ‖ζ‖) := div_le_div_of_nonneg_right h2mζ (by positivity)
      _ = 1 / 2 := by field_simp [norm_ne_zero_iff.mpr hζ_ne]
  refine ⟨u, by rw [hu_eval x, hvx]; simp, hu_ball, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have hb : ‖A.toContinuousMap u y - 1 / 2‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using hu_ball y
    calc ‖A.toContinuousMap u y‖ = ‖(A.toContinuousMap u y - 1 / 2) + 1 / 2‖ := by congr 1; ring
      _ ≤ ‖A.toContinuousMap u y - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hb (by norm_num)
      _ = 1 := by norm_num
  · rw [hu_eval y]
    set z : ℂ := A.toContinuousMap v y
    set ζ : ℂ := 1 + (M : ℂ) * (1 - z)
    have hz_out : ‖z‖ ≤ 1 / 2 := hv_out y (by simpa using hy)
    have hζ_re : 1 + M / 2 ≤ ζ.re := by
      dsimp [ζ]
      simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
      nlinarith [Complex.re_le_norm z]
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (hζ_re.trans (Complex.re_le_norm ζ))

private lemma split_dyadic_closedBall_sum {u : ℕ → ℂ}
    (hu_ball : ∀ n : ℕ, u n ∈ closedBall (1 / 2 : ℂ) (1 / 2))
    (hu_le1 : ∀ n : ℕ, ‖u n‖ ≤ 1) (n : ℕ) :
    ∃ wOther : ℂ, wOther ∈ closedBall (1 / 2 : ℂ) (1 / 2) ∧
      (∑' k : ℕ, (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * u k) =
        ((1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * wOther +
          (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * u n := by
  set cₙ : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hcₙ_pos : 0 < cₙ := by positivity
  have hcₙ_le : cₙ ≤ 1 / 2 := by
    dsimp [cₙ]; rw [pow_succ']
    exact (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (pow_le_one₀ (n := n) (by norm_num) (by norm_num : (2 : ℝ)⁻¹ ≤ 1))).trans_eq (by norm_num)
  have h1mcₙ_pos : 0 < 1 - cₙ := by linarith
  let rem : ℕ → ℂ := fun k ↦ if k = n then 0 else (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * u k
  let remR : ℕ → ℝ := fun k ↦ if k = n then 0 else (2 : ℝ)⁻¹ ^ (k + 1)
  have hremR_sum : Summable remR := Summable.of_nonneg_of_le
    (fun k ↦ by dsimp [remR]; split_ifs <;> positivity)
    (fun k ↦ by dsimp [remR]; split_ifs <;> [positivity; exact le_rfl]) dyadic_summable
  have hremR_tsum : (∑' k : ℕ, remR k) = 1 - cₙ := by
    have hadd : (fun k : ℕ ↦ remR k + if k = n then cₙ else 0) =
        fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) := by
      ext k; dsimp [remR, cₙ]; split_ifs with hk <;> [subst hk; skip] <;> ring
    have hite_sum : Summable (fun k : ℕ ↦ if k = n then cₙ else 0) :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by
          split_ifs with hk
          · subst hk; exact le_rfl
          · positivity) dyadic_summable
    have h1 : (∑' k : ℕ, remR k) + cₙ = 1 := by
      rw [← tsum_ite_eq n (fun _ : ℕ ↦ cₙ), ← hremR_sum.tsum_add hite_sum, hadd, dyadic_tsum]
    linarith
  have hrem_sum : Summable rem := Summable.of_norm_bounded dyadic_summable fun k ↦ by
    dsimp [rem]; split_ifs
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hu_le1 k)
  let wOther : ℂ := ((1 - cₙ)⁻¹ : ℝ) * ∑' k : ℕ, rem k
  refine ⟨wOther, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    let halfRem : ℕ → ℂ := fun k ↦ (remR k : ℂ) * (1 / 2 : ℂ)
    have hhalfRem_sum : Summable halfRem :=
      (Complex.ofRealCLM.summable hremR_sum).mul_right (1 / 2 : ℂ)
    have hhalfRem_tsum : (∑' k : ℕ, halfRem k) = ((1 - cₙ : ℝ) : ℂ) * (1 / 2 : ℂ) := by
      dsimp [halfRem]; rw [tsum_mul_right, ← Complex.ofReal_tsum, hremR_tsum]
    have hdiff_sum : Summable fun k : ℕ ↦ rem k - halfRem k := hrem_sum.sub hhalfRem_sum
    have hdiff_le : ‖(∑' k : ℕ, rem k) - ((1 - cₙ : ℝ) : ℂ) * (1 / 2 : ℂ)‖ ≤
        (1 - cₙ) * (1 / 2) := by
      rw [← hhalfRem_tsum, ← hrem_sum.tsum_sub hhalfRem_sum]
      refine (norm_tsum_le_tsum_norm hdiff_sum.norm).trans ?_
      refine (hdiff_sum.norm.tsum_le_tsum (fun k ↦ ?_) (hremR_sum.mul_right _)).trans_eq
        (by rw [tsum_mul_right, hremR_tsum])
      dsimp [rem, halfRem, remR]; split_ifs
      · simp
      · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [mem_closedBall, dist_eq_norm] using hu_ball k) (by positivity)
    have hdiv : wOther - 1 / 2 =
        ((1 - cₙ)⁻¹ : ℝ) * ((∑' k : ℕ, rem k) - ((1 - cₙ : ℝ) : ℂ) * (1 / 2 : ℂ)) := by
      dsimp [wOther]
      rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h1mcₙ_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hdiv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1mcₙ_pos.le)]
    exact (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr h1mcₙ_pos.le)).trans_eq
      (by field_simp [h1mcₙ_pos.ne'])
  · have hmul : ((1 - cₙ : ℝ) : ℂ) * wOther = ∑' k : ℕ, rem k := by
      dsimp [wOther]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h1mcₙ_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hmul]
    have hadd : (fun k : ℕ ↦ rem k + if k = n then (cₙ : ℂ) * u n else 0) =
        fun k : ℕ ↦ (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * u k := by
      ext k; dsimp [rem, cₙ]; split_ifs with hk <;> [subst hk; skip] <;> ring
    have hite_sum : Summable (fun k : ℕ ↦ if k = n then (cₙ : ℂ) * u n else 0) :=
      Summable.of_norm_bounded dyadic_summable fun k ↦ by
        split_ifs with hk
        · subst hk; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcₙ_pos.le]
          exact mul_le_of_le_one_right hcₙ_pos.le (hu_le1 k)
        · simp
    rw [← tsum_ite_eq n (fun _ : ℕ ↦ (cₙ : ℂ) * u n), ← hrem_sum.tsum_add hite_sum, hadd]

private lemma weighted_series_props
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    {x : X} {F₀ : Set X} {δ : ℝ} (u : ℕ → A)
    (hu_x : ∀ n, A.toContinuousMap (u n) x = 1)
    (hu_ball : ∀ n y, A.toContinuousMap (u n) y ∈ closedBall (1 / 2 : ℂ) (1 / 2))
    (hu_le1 : ∀ n y, ‖A.toContinuousMap (u n) y‖ ≤ 1)
    (hu_out : ∀ n, ∀ y ∈ F₀, ‖A.toContinuousMap (u n) y‖ ≤ δ / 2) :
    ∃ U : A, (∀ y : X, A.toContinuousMap U y =
        ∑' n : ℕ, (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * A.toContinuousMap (u n) y) ∧
      A.toContinuousMap U x = 1 ∧
      (∀ y : X, A.toContinuousMap U y ∈ closedBall (1 / 2 : ℂ) (1 / 2)) ∧
      (∀ y : X, ‖A.toContinuousMap U y‖ ≤ 1) ∧
      (∀ y : X, ‖1 - A.toContinuousMap U y‖ ≤ 1) ∧
      (∀ y ∈ F₀, ‖A.toContinuousMap U y‖ ≤ δ / 2) := by
  have hsum_u : Summable fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) • u n := by
    refine Summable.of_norm_bounded dyadic_summable fun n ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hA (u n)]
    exact mul_le_of_le_one_right (by positivity)
      ((ContinuousMap.norm_le _ zero_le_one).mpr (hu_le1 n))
  let U : A := ∑' n : ℕ, (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) • u n
  have heval_cont : ∀ y : X, Continuous (A.evalAlgHom y) := fun y ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom y) 1 fun g ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap g) y).trans (A.supNorm_le_norm g)
  have hU_apply : ∀ y : X, A.toContinuousMap U y =
      ∑' n : ℕ, (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * A.toContinuousMap (u n) y := fun y ↦ by
    have htsum := (hsum_u.hasSum.map (A.evalAlgHom y) (heval_cont y)).tsum_eq
    simpa [U, BanachFunctionAlgebra.evalAlgHom_apply] using htsum.symm
  have hUx : A.toContinuousMap U x = 1 := by
    rw [hU_apply x]; simp only [hu_x, mul_one]
    rw [← Complex.ofReal_tsum, dyadic_tsum, Complex.ofReal_one]
  have hsum_term : ∀ y : X, Summable fun n : ℕ ↦
      (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * A.toContinuousMap (u n) y := fun y ↦
    Summable.of_norm_bounded dyadic_summable fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hu_le1 n y)
  have hsum_half : Summable fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * (1 / 2 : ℂ) :=
    (Complex.ofRealCLM.summable dyadic_summable).mul_right (1 / 2 : ℂ)
  have htsum_half : (∑' n : ℕ, (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * (1 / 2 : ℂ)) = 1 / 2 := by
    rw [tsum_mul_right, ← Complex.ofReal_tsum, dyadic_tsum, Complex.ofReal_one, one_mul]
  have hU_ball : ∀ y : X, A.toContinuousMap U y ∈ closedBall (1 / 2 : ℂ) (1 / 2) := fun y ↦ by
    rw [mem_closedBall, dist_eq_norm, hU_apply y, ← htsum_half,
      ← (hsum_term y).tsum_sub hsum_half]
    have hsum_diff : Summable fun n : ℕ ↦
        (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * (A.toContinuousMap (u n) y - 1 / 2) :=
      Summable.of_norm_bounded (dyadic_summable.mul_right (1 / 2)) fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [mem_closedBall, dist_eq_norm] using hu_ball n y) (by positivity)
    rw [show (fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * A.toContinuousMap (u n) y -
      (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * (1 / 2 : ℂ)) =
      fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * (A.toContinuousMap (u n) y - 1 / 2) by
      ext n; ring]
    refine (norm_tsum_le_tsum_norm hsum_diff.norm).trans ?_
    refine (hsum_diff.norm.tsum_le_tsum (fun n ↦ ?_) (dyadic_summable.mul_right _)).trans_eq
      (by rw [tsum_mul_right, dyadic_tsum, one_mul])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [mem_closedBall, dist_eq_norm] using hu_ball n y) (by positivity)
  have hU_le1 : ∀ y : X, ‖A.toContinuousMap U y‖ ≤ 1 := fun y ↦ by
    have hb : ‖A.toContinuousMap U y - 1 / 2‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using hU_ball y
    calc ‖A.toContinuousMap U y‖ = ‖(A.toContinuousMap U y - 1 / 2) + 1 / 2‖ := by congr 1; ring
      _ ≤ ‖A.toContinuousMap U y - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hb (by norm_num)
      _ = 1 := by norm_num
  have h1mU_le1 : ∀ y : X, ‖1 - A.toContinuousMap U y‖ ≤ 1 := fun y ↦ by
    have hb : ‖A.toContinuousMap U y - 1 / 2‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using hU_ball y
    calc ‖1 - A.toContinuousMap U y‖
          = ‖(1 / 2 : ℂ) - (A.toContinuousMap U y - 1 / 2)‖ := by congr 1; ring
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖A.toContinuousMap U y - 1 / 2‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (by norm_num) hb
      _ = 1 := by norm_num
  have hU_F₀ : ∀ y ∈ F₀, ‖A.toContinuousMap U y‖ ≤ δ / 2 := fun y hy ↦ by
    rw [hU_apply y]
    refine (norm_tsum_le_tsum_norm (hsum_term y).norm).trans ?_
    refine ((hsum_term y).norm.tsum_le_tsum (fun n ↦ ?_) (dyadic_summable.mul_right _)).trans_eq
      (by rw [tsum_mul_right, dyadic_tsum, one_mul])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hu_out n y hy) (by positivity)
  exact ⟨U, hU_apply, hUx, hU_ball, hU_le1, h1mU_le1, hU_F₀⟩

private lemma infDist_complexFaceAt_le
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    {x : X} (hx : x ∈ A.choquetBoundary) {f : A} (hf_sph : f ∈ sphere (0 : A) 1)
    {α φ : ℂ} (hfx : A.toContinuousMap f x = α) (hφ : ‖φ‖ = 1) {r : ℝ} (hr : |r| < 1)
    (hα_eq : α = (r : ℂ) * φ) :
    infDist f (complexFaceAt (evalDualA A hA x) φ) ≤ 1 - r := by
  have hx_sb : x ∈ A.strongBoundary := by rw [hA.strongBoundary_eq_choquetBoundary]; exact hx
  have hf_norm : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
  have h1mr_pos : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have hφ_α : ‖φ - α‖ = 1 - r := by
    rw [hα_eq, show φ - (r : ℂ) * φ = ((1 - r : ℝ) : ℂ) * φ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr_pos.le, hφ, mul_one]
  refine le_of_forall_pos_lt_add fun τ hτ ↦ ?_
  set δ : ℝ := min (1 / 2) (τ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h3δ_lt : 3 * δ < τ := by linarith [min_le_right (1 / 2 : ℝ) (τ / 4)]
  let aδ : A := ((1 - δ : ℝ) : ℂ) • f
  let γ : ℂ := A.toContinuousMap aδ x
  let s : ℝ := (1 - δ) * r
  have hγ_eq : γ = (s : ℂ) * φ := by
    simp only [γ, aδ, map_smul, ContinuousMap.smul_apply, smul_eq_mul, hfx, hα_eq, s]
    push_cast; ring
  have hs_lt : |s| < 1 := by
    have h1mδ : 1 - δ ≤ 1 := by linarith
    rw [abs_mul, abs_of_pos (sub_pos.mpr hδ_lt)]
    exact (mul_le_mul_of_nonneg_right h1mδ (abs_nonneg r)).trans_lt (by rwa [one_mul])
  have haδ_norm : ‖aδ‖ = 1 - δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hf_norm, mul_one]
  let ε : ℝ := 1 - |s|
  have hε_pos : 0 < ε := sub_pos.mpr hs_lt
  let η : ℝ := min δ (ε / 4)
  have hη_pos : 0 < η := lt_min hδ_pos (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_ε : η ≤ ε / 4 := min_le_right _ _
  let F₀ : Set X := {y : X | η ≤ ‖A.toContinuousMap aδ y - γ‖}
  let F : ℕ → Set X := fun n ↦
    {y : X | η / 2 ^ (n + 1) ≤ ‖A.toContinuousMap aδ y - γ‖ ∧
      ‖A.toContinuousMap aδ y - γ‖ ≤ η / 2 ^ n}
  have hF₀_closed : IsClosed F₀ :=
    isClosed_le continuous_const ((A.toContinuousMap aδ).continuous.sub continuous_const).norm
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (isClosed_le continuous_const ((A.toContinuousMap aδ).continuous.sub continuous_const).norm
      ).inter
      (isClosed_le ((A.toContinuousMap aδ).continuous.sub continuous_const).norm continuous_const)
  let M : ℝ := 2 * max (2 / δ) (8 / ε)
  have hM_pos : 0 < M := by positivity
  have hM_δ : (1 + M / 2)⁻¹ ≤ δ / 2 := by
    have h2 : 2 / δ ≤ 1 + M / 2 := by linarith [le_max_left (2 / δ) (8 / ε)]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc 1 * 2 = δ * (2 / δ) := by field_simp
      _ ≤ δ * (1 + M / 2) := mul_le_mul_of_nonneg_left h2 hδ_pos.le
  have hM_ε : (1 + M / 2)⁻¹ ≤ ε / 8 := by
    have h2 : 8 / ε ≤ 1 + M / 2 := by linarith [le_max_right (2 / δ) (8 / ε)]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc 1 * 8 = ε * (8 / ε) := by field_simp
      _ ≤ ε * (1 + M / 2) := mul_le_mul_of_nonneg_left h2 hε_pos.le
  have hex_u : ∀ n : ℕ, ∃ u : A,
      A.toContinuousMap u x = 1 ∧
      (∀ y : X, A.toContinuousMap u y ∈ closedBall (1 / 2 : ℂ) (1 / 2)) ∧
      (∀ y : X, ‖A.toContinuousMap u y‖ ≤ 1) ∧
      (∀ y ∈ F₀ ∪ F n, ‖A.toContinuousMap u y‖ ≤ min (δ / 2) (ε / 8)) := by
    intro n
    have hxU : x ∉ F₀ ∪ F n := by
      rintro (hx0 | hxn)
      · have : η ≤ 0 := by simpa [F₀, γ] using hx0
        linarith
      · have : η / 2 ^ (n + 1) ≤ 0 := by simpa [F, γ] using hxn.1
        have hpos : 0 < η / 2 ^ (n + 1) := by positivity
        linarith
    obtain ⟨u, hux, hub, hu1, huout⟩ :=
      inv_one_add_peaking A hA hx_sb (hF₀_closed.union (hF_closed n)) hxU hM_pos
    exact ⟨u, hux, hub, hu1, fun y hy ↦ (huout y hy).trans (le_min hM_δ hM_ε)⟩
  choose u hu_x hu_ball hu_le1 hu_out using hex_u
  obtain ⟨U, hU_apply, hUx, hU_ball, hU_le1, h1mU_le1, hU_F₀⟩ :=
    weighted_series_props A hA u hu_x hu_ball hu_le1
      fun n y hy ↦ (hu_out n y (Or.inl hy)).trans (min_le_left _ _)
  let g : A := ((1 : A) - U) * aδ + φ • U
  have hgx : A.toContinuousMap g x = φ := by
    simp only [g, map_add, map_mul, map_sub, map_one, map_smul, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hUx, sub_self, zero_mul, mul_one, zero_add]
  have hgf_dist : ‖g - f‖ ≤ (1 - r) + 3 * δ := by
    have hsub_norm : ‖aδ - f‖ = δ := by
      rw [show aδ - f = ((-δ : ℝ) : ℂ) • f by
        apply A.toContinuousMap_injective; ext y; simp [aδ]; ring,
        norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hδ_pos.le, hf_norm, mul_one]
    have haδ_sub_f_y : ∀ y : X, ‖A.toContinuousMap (aδ - f) y‖ ≤ δ := fun y ↦ by
      rw [← hsub_norm, hA (aδ - f)]; exact ContinuousMap.norm_coe_le_norm _ y
    have hdecomp_gmf : ∀ y : X, A.toContinuousMap (g - f) y =
        A.toContinuousMap U y * (φ - A.toContinuousMap aδ y) +
          A.toContinuousMap (aδ - f) y := fun y ↦ by
      simp only [g, map_sub, map_add, map_mul, map_one, map_smul, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]; ring
    rw [hA (g - f)]
    refine (ContinuousMap.norm_le _ (by linarith)).mpr fun y ↦ ?_
    rw [hdecomp_gmf y]
    by_cases hy₀ : y ∈ F₀
    · have haδy_le : ‖A.toContinuousMap aδ y‖ ≤ 1 :=
        ((ContinuousMap.norm_coe_le_norm _ y).trans ((hA aδ).symm ▸ haδ_norm.le)).trans
          (by linarith)
      have h1 : ‖A.toContinuousMap U y * (φ - A.toContinuousMap aδ y) +
          A.toContinuousMap (aδ - f) y‖ ≤ (δ / 2) * (1 + ‖A.toContinuousMap aδ y‖) + δ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).le.trans (mul_le_mul (hU_F₀ y hy₀)
          ((norm_sub_le _ _).trans (by rw [hφ])) (norm_nonneg _) (by positivity)))
          (haδ_sub_f_y y))
      nlinarith
    · have hy_lt : ‖A.toContinuousMap aδ y - γ‖ < η := by simpa [F₀] using hy₀
      have hγα : ‖γ - α‖ ≤ δ := by
        have hsub : γ - α = ((-δ : ℝ) : ℂ) * α := by
          simp only [γ, aδ, map_smul, ContinuousMap.smul_apply, smul_eq_mul, hfx]; push_cast; ring
        have hαn : ‖α‖ = |r| := by
          rw [hα_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hφ, mul_one]
        rw [hsub, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hδ_pos.le, hαn]
        nlinarith [abs_lt.mp hr]
      have hφ_aδ : ‖φ - A.toContinuousMap aδ y‖ ≤ (1 - r) + 2 * δ := by
        rw [show φ - A.toContinuousMap aδ y =
          (φ - α) + (α - γ) + (γ - A.toContinuousMap aδ y) by ring]
        calc ‖(φ - α) + (α - γ) + (γ - A.toContinuousMap aδ y)‖
              ≤ ‖φ - α‖ + ‖α - γ‖ + ‖γ - A.toContinuousMap aδ y‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = ‖φ - α‖ + ‖γ - α‖ + ‖A.toContinuousMap aδ y - γ‖ := by
              rw [norm_sub_rev α γ, norm_sub_rev γ (A.toContinuousMap aδ y)]
          _ ≤ (1 - r) + δ + η := by rw [hφ_α]; linarith
          _ ≤ (1 - r) + 2 * δ := by linarith
      calc ‖A.toContinuousMap U y * (φ - A.toContinuousMap aδ y) +
              A.toContinuousMap (aδ - f) y‖
            ≤ ‖A.toContinuousMap U y‖ * ‖φ - A.toContinuousMap aδ y‖ +
              ‖A.toContinuousMap (aδ - f) y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le le_rfl)
        _ ≤ 1 * ((1 - r) + 2 * δ) + δ :=
            add_le_add (mul_le_mul (hU_le1 y) hφ_aδ (norm_nonneg _) zero_le_one) (haδ_sub_f_y y)
        _ = (1 - r) + 3 * δ := by ring
  have hg_le1 : ‖g‖ ≤ 1 := by
    rw [hA g]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun y ↦ ?_
    have hgy_decomp : A.toContinuousMap g y =
        ((1 - A.toContinuousMap U y) * (s : ℂ) + A.toContinuousMap U y) * φ +
          (1 - A.toContinuousMap U y) * (A.toContinuousMap aδ y - γ) := by
      simp only [g, map_add, map_mul, map_sub, map_one, map_smul, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul, hγ_eq]; ring
    by_cases hy₀ : y ∈ F₀
    · have haδ_y : ‖A.toContinuousMap aδ y‖ ≤ 1 - δ :=
        (ContinuousMap.norm_coe_le_norm (A.toContinuousMap aδ) y).trans
          ((hA aδ).symm ▸ haδ_norm.le)
      have hgy_simp : A.toContinuousMap g y =
          (1 - A.toContinuousMap U y) * A.toContinuousMap aδ y + A.toContinuousMap U y * φ := by
        simp only [g, map_add, map_mul, map_sub, map_one, map_smul, ContinuousMap.add_apply,
          ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
          ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hgy_simp]
      calc ‖(1 - A.toContinuousMap U y) * A.toContinuousMap aδ y + A.toContinuousMap U y * φ‖
            ≤ ‖1 - A.toContinuousMap U y‖ * ‖A.toContinuousMap aδ y‖ +
              ‖A.toContinuousMap U y‖ * ‖φ‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ 1 * (1 - δ) + (δ / 2) * 1 := by
            rw [hφ]; exact add_le_add (mul_le_mul (h1mU_le1 y) haδ_y (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_right (hU_F₀ y hy₀) zero_le_one)
        _ ≤ 1 := by linarith
    · by_cases hyγ : A.toContinuousMap aδ y = γ
      · rw [hgy_decomp, hyγ, sub_self, mul_zero, add_zero, norm_mul, hφ, mul_one]
        exact line_convex_bound hs_lt (hU_ball y)
      · have hd_pos : 0 < ‖A.toContinuousMap aδ y - γ‖ := norm_sub_pos_iff.mpr hyγ
        have hd_lt : ‖A.toContinuousMap aδ y - γ‖ < η := by simpa [F₀] using hy₀
        have hex_k : ∃ k : ℕ, η / 2 ^ k ≤ ‖A.toContinuousMap aδ y - γ‖ := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hd_pos hη_pos)
            (by norm_num : (2 : ℝ)⁻¹ < 1)
          rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hη_pos, one_mul] at hk
          exact ⟨k, (div_le_iff₀ (by positivity)).mpr hk.le⟩
        classical
        let k₀ : ℕ := Nat.find hex_k
        have hk₀_spec : η / 2 ^ k₀ ≤ ‖A.toContinuousMap aδ y - γ‖ := Nat.find_spec hex_k
        have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, div_one] at hk₀_spec; linarith
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
        have hy_Fn : y ∈ F n := by
          rw [hn] at hk₀_spec; exact ⟨hk₀_spec, le_of_not_ge (Nat.find_min hex_k (by omega))⟩
        set cₙ : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
        have hcₙ_pos : 0 < cₙ := by positivity
        have hcₙ_le : cₙ ≤ 1 / 2 := by
          dsimp [cₙ]; rw [pow_succ']
          exact (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 2⁻¹)
            (pow_le_one₀ (n := n) (by norm_num) (by norm_num : (2 : ℝ)⁻¹ ≤ 1))).trans_eq
            (by norm_num)
        have h1mcₙ_pos : 0 < 1 - cₙ := by linarith
        obtain ⟨wOther, hwOther_ball, hU_split⟩ := split_dyadic_closedBall_sum
          (fun k ↦ hu_ball k y) (fun k ↦ hu_le1 k y) n
        rw [← hU_apply y] at hU_split
        set wₙ : ℂ := A.toContinuousMap (u n) y
        have hwₙ_le : ‖wₙ‖ ≤ ε / 8 := (hu_out n y (Or.inr hy_Fn)).trans (min_le_right _ _)
        have hline_split : (1 - A.toContinuousMap U y) * (s : ℂ) + A.toContinuousMap U y =
            ((1 - cₙ : ℝ) : ℂ) * ((1 - wOther) * (s : ℂ) + wOther) +
              (cₙ : ℂ) * ((1 - wₙ) * (s : ℂ) + wₙ) := by
          rw [hU_split]; dsimp [cₙ]; push_cast; ring
        have hterm_other : ‖(1 - wOther) * (s : ℂ) + wOther‖ ≤ 1 :=
          line_convex_bound hs_lt hwOther_ball
        have hterm_n : ‖(1 - wₙ) * (s : ℂ) + wₙ‖ ≤ 1 - (3 / 4 : ℝ) * ε := by
          rw [show (1 - wₙ) * (s : ℂ) + wₙ = (s : ℂ) + (1 - (s : ℂ)) * wₙ by ring]
          have h1s : ‖1 - (s : ℂ)‖ ≤ 2 := by
            calc ‖(1 : ℂ) - s‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
              _ = 1 + |s| := by rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 2 := by linarith [(abs_lt.mp hs_lt).2]
          calc ‖(s : ℂ) + (1 - (s : ℂ)) * wₙ‖
                ≤ ‖(s : ℂ)‖ + ‖1 - (s : ℂ)‖ * ‖wₙ‖ :=
                (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le)
            _ ≤ |s| + 2 * (ε / 8) := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact add_le_add le_rfl (mul_le_mul h1s hwₙ_le (norm_nonneg _) zero_le_two)
            _ = 1 - (3 / 4 : ℝ) * ε := by dsimp [ε]; ring
        have hpart1 : ‖((1 - A.toContinuousMap U y) * (s : ℂ) + A.toContinuousMap U y) * φ‖ ≤
            1 - cₙ * (3 / 4 : ℝ) * ε := by
          rw [norm_mul, hφ, mul_one, hline_split]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg h1mcₙ_pos.le, Real.norm_of_nonneg hcₙ_pos.le]
          calc (1 - cₙ) * ‖(1 - wOther) * (s : ℂ) + wOther‖ + cₙ * ‖(1 - wₙ) * (s : ℂ) + wₙ‖
                ≤ (1 - cₙ) * 1 + cₙ * (1 - (3 / 4 : ℝ) * ε) :=
                add_le_add (mul_le_mul_of_nonneg_left hterm_other h1mcₙ_pos.le)
                  (mul_le_mul_of_nonneg_left hterm_n hcₙ_pos.le)
            _ = 1 - cₙ * (3 / 4 : ℝ) * ε := by ring
        have hpart2 : ‖(1 - A.toContinuousMap U y) * (A.toContinuousMap aδ y - γ)‖ ≤
            cₙ * (1 / 2 : ℝ) * ε := by
          have hpow : η / 2 ^ n = 2 * cₙ * η := by
            dsimp [cₙ]; rw [inv_pow, pow_succ']; field_simp
          have hdist_y : ‖A.toContinuousMap aδ y - γ‖ ≤ cₙ * (1 / 2 : ℝ) * ε := by
            calc ‖A.toContinuousMap aδ y - γ‖ ≤ η / 2 ^ n := hy_Fn.2
              _ = 2 * cₙ * η := hpow
              _ ≤ 2 * cₙ * (ε / 4) := mul_le_mul_of_nonneg_left hη_le_ε (by positivity)
              _ = cₙ * (1 / 2 : ℝ) * ε := by ring
          exact (norm_mul _ _).le.trans ((mul_le_mul (h1mU_le1 y) hdist_y (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _))
        rw [hgy_decomp]
        exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans (by
          linarith [show 0 ≤ cₙ * (1 / 4 : ℝ) * ε by positivity]))
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm hg_le1 ?_
    calc (1 : ℝ) = ‖φ‖ := hφ.symm
      _ = ‖evalDualA A hA x g‖ := by rw [evalDualA_apply, hgx]
      _ ≤ ‖evalDualA A hA x‖ * ‖g‖ := (evalDualA A hA x).le_opNorm g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_evalDualA_le_one A hA x) (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  have hg_mem : g ∈ complexFaceAt (evalDualA A hA x) φ :=
    (mem_complexFaceAt_iff).mpr ⟨mem_sphere_zero_iff_norm.mpr hg_norm, by rw [evalDualA_apply, hgx]⟩
  calc infDist f (complexFaceAt (evalDualA A hA x) φ) ≤ dist f g := infDist_le_dist_of_mem hg_mem
    _ = ‖g - f‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ (1 - r) + 3 * δ := hgf_dist
    _ < (1 - r) + τ := by linarith

/-- For any Choquet boundary point `x` of a nontrivial uniform algebra `A` and any scalar
`\alpha \in \mathbb{C}` with `|\alpha| \le 1`, the set `M_{\delta_x, \alpha}` equals the sphere
slice `F_{\delta_x, \alpha}`. -/
theorem uniformAlgebra_complexMSet_eq
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Nontrivial A]
    {x : X} (hx : x ∈ A.choquetBoundary) {α : ℂ} (hα : α ∈ closedBall (0 : ℂ) 1) :
    complexMSet (evalDualA A hA x) α = complexFaceAt (evalDualA A hA x) α := by
  refine subset_antisymm (complexMSet_subset_complexFaceAt A hA x α) ?_
  intro f hf
  rw [mem_complexFaceAt_iff, evalDualA_apply] at hf
  rw [mem_complexMSet_iff]
  refine ⟨hf.1, ?_⟩
  have hα_le : ‖α‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hα
  let θ : ℂ := complexUnitDir α
  have hθ_norm : ‖θ‖ = 1 := norm_complexUnitDir α
  have hα_eq : ((‖α‖ : ℂ)) * θ = α := by
    by_cases hα0 : α = 0
    · simp [hα0]
    · dsimp [θ]; rw [complexUnitDir_of_ne_zero hα0]
      exact mul_div_cancel₀ α (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0))
  rcases eq_or_lt_of_le hα_le with hα1 | hα_lt
  · constructor
    · have hα_θ : α = θ := by rw [← hα_eq, hα1, Complex.ofReal_one, one_mul]
      have hf_mem : f ∈ complexFaceAt (evalDualA A hA x) θ :=
        (mem_complexFaceAt_iff).mpr ⟨hf.1, by rw [evalDualA_apply, hf.2, hα_θ]⟩
      rw [hα1, sub_self]
      exact (infDist_zero_of_mem hf_mem).le
    · have hneg_mem : (-f) ∈ complexFaceAt (evalDualA A hA x) (-θ) := by
        rw [mem_complexFaceAt_iff, evalDualA_apply]
        refine ⟨by simpa [mem_sphere_zero_iff_norm] using hf.1, ?_⟩
        have hα_θ : α = θ := by rw [← hα_eq, hα1, Complex.ofReal_one, one_mul]
        rw [map_neg, ContinuousMap.neg_apply, hf.2, hα_θ]
      have hdist : dist f (-f) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ f, norm_smul,
          Real.norm_of_nonneg zero_le_two, mem_sphere_zero_iff_norm.mp hf.1, mul_one]
      rw [hα1]
      exact (infDist_le_dist_of_mem hneg_mem).trans (by rw [hdist]; norm_num)
  · constructor
    · exact infDist_complexFaceAt_le A hA hx hf.1 hf.2 hθ_norm
        (by simpa [abs_of_nonneg (norm_nonneg α)] using hα_lt) hα_eq.symm
    · have hneg_norm : ‖-θ‖ = 1 := by rw [norm_neg, hθ_norm]
      have hα_neg : α = ((-‖α‖ : ℝ) : ℂ) * (-θ) := by
        push_cast; rw [neg_mul_neg]; exact hα_eq.symm
      have hres := infDist_complexFaceAt_le A hA hx hf.1 hf.2 hneg_norm
        (by simpa [abs_neg, abs_of_nonneg (norm_nonneg α)] using hα_lt) hα_neg
      simpa [sub_neg_eq_add] using hres

end ComplexMSet

end Papers.arxiv_2107_01515
