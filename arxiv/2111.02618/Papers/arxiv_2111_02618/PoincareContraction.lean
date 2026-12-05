module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperbolicHarmonic.MobiusExt
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Poincaré-Ball Hyperbolic Distance Contraction from Gradient Bounds

Differential-to-metric integration along involutive Möbius geodesics on the Euclidean unit ball
$\mathbb{B}^n$: any differentiable map $u : \mathbb{B}^n \to (-1, 1)$ satisfying
$\|\nabla u(z)\| \le C (1 - u(z)^2) / (1 - \|z\|^2)$ is $C$-Lipschitz from the $n$-dimensional
Poincaré ball metric $d_{h_n}$ to the two-dimensional Poincaré disk metric $d_{h_2}$.

## Main declarations

* `norm_euclideanSpace_single_zero`: Euclidean norm of the first basis vector embedding
  `EuclideanSpace.single (0 : Fin 2) a`.
* `poincareBallDist_single_two_eq_abs_artanh`: isometric identification of the Poincaré distance
  along the first coordinate axis of $\mathbb{B}^2$ with $|{\rm artanh}(a) - {\rm artanh}(b)|$.
* `abs_artanh_sub_artanh_le_mul_poincareBallDist_of_gradient_bound`: hyperbolic `artanh`
  Lipschitz estimate on `Metric.PoincareBall (EuclideanSpace ℝ (Fin n))`.
* `poincareBallDist_le_mul_of_gradient_bound`: $C$-Lipschitz contraction from
  `Metric.PoincareBall (EuclideanSpace ℝ (Fin n))` to
  `Metric.PoincareBall (EuclideanSpace ℝ (Fin 2))`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, Theorem `\label{thm2.6}` (lines 497–509) and hyperbolic-distance Schwarz–Pick
    corollary (lines 584–588): `poincareBallDist_single_two_eq_abs_artanh`,
    `abs_artanh_sub_artanh_le_mul_poincareBallDist_of_gradient_bound`,
    `poincareBallDist_le_mul_of_gradient_bound`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

/-- Euclidean norm of `EuclideanSpace.single (0 : Fin 2) a` equals `|a|`. -/
theorem norm_euclideanSpace_single_zero (a : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 2) a‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(Pi.single (0 : Fin 2) a : Fin 2 → ℝ) 0‖ ^ 2 +
    ‖(Pi.single (0 : Fin 2) a : Fin 2 → ℝ) 1‖ ^ 2) = |a|
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Poincaré distance between two points `(a, 0)` and `(b, 0)` on the first coordinate axis of
`Metric.PoincareBall (EuclideanSpace ℝ (Fin 2))` equals `|Real.artanh a - Real.artanh b|`. -/
theorem poincareBallDist_single_two_eq_abs_artanh {a b : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    dist
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) a, by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr ha⟩)
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) b, by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr hb⟩) =
    |Real.artanh a - Real.artanh b| := by
  have ha1 : |a| < 1 := abs_lt.mpr ha
  have hb1 : |b| < 1 := abs_lt.mpr hb
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have h1ab : 0 < 1 - a * b := by
    have hab : a * b ≤ |a| * |b| := (le_abs_self _).trans_eq (abs_mul a b)
    nlinarith [abs_nonneg a, abs_nonneg b]
  set q := (a - b) / (1 - a * b)
  have hq_mem : q ∈ Ioo (-1 : ℝ) 1 := Real.sub_div_one_sub_mul_mem_Ioo ha hb
  set t := |q|
  have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg q], abs_lt.mpr hq_mem⟩
  have ht_eq : t = |a - b| / (1 - a * b) := by
    dsimp only [t, q]
    rw [abs_div, abs_of_pos h1ab]
  have h1t2 : 1 - t ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 - a * b) ^ 2 := by
    rw [ht_eq, div_pow, sq_abs]
    field_simp [h1ab.ne']
    ring
  have hsqrt_t : Real.sqrt (1 - t ^ 2) = Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) / (1 - a * b) := by
    rw [h1t2, Real.sqrt_div (mul_nonneg h1a2.le h1b2.le), Real.sqrt_sq h1ab.le]
  have hsub_single :
      EuclideanSpace.single (0 : Fin 2) a - EuclideanSpace.single (0 : Fin 2) b =
        EuclideanSpace.single (0 : Fin 2) (a - b) := by
    ext i
    fin_cases i <;> simp
  rw [Metric.PoincareBall.dist_eq, Metric.PoincareBall.val_ofBall, Metric.PoincareBall.val_ofBall,
    dist_eq_norm, hsub_single, norm_euclideanSpace_single_zero, norm_euclideanSpace_single_zero,
    norm_euclideanSpace_single_zero, sq_abs, sq_abs, Real.artanh_sub ha hb, ← Real.artanh_abs]
  change Real.arsinh (|a - b| / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) = Real.artanh t
  have hsinh : Real.sinh (Real.artanh t) = |a - b| / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    rw [Real.sinh_artanh ht_mem, hsqrt_t, ht_eq, div_div_div_cancel_right₀ h1ab.ne']
  rw [← hsinh, Real.arsinh_sinh]

/-- Hyperbolic `artanh` Lipschitz bound on `Metric.PoincareBall (EuclideanSpace ℝ (Fin n))` for
any differentiable `u : 𝔹ⁿ → (-1, 1)` satisfying
`‖gradient u z‖ ≤ C * (1 - u z ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem abs_artanh_sub_artanh_le_mul_poincareBallDist_of_gradient_bound {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : DifferentiableOn ℝ u (ball 0 1))
    (hbdd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u z ∈ Ioo (-1 : ℝ) 1)
    (hgrad : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient u z‖ ≤ C * (1 - u z ^ 2) / (1 - ‖z‖ ^ 2))
    (x₁ x₂ : Metric.PoincareBall (EuclideanSpace ℝ (Fin n))) :
    |Real.artanh (u x₁.1) - Real.artanh (u x₂.1)| ≤ C * dist x₁ x₂ := by
  let En := EuclideanSpace ℝ (Fin n)
  set y₂ : En := realBallMobius x₁.1 x₂.1
  have hy₂ : y₂ ∈ ball (0 : En) 1 := mapsTo_ball_realBallMobius x₁.2 x₂.2
  have hφy₂ : realBallMobius x₁.1 y₂ = x₂.1 :=
    realBallMobius_realBallMobius x₁.2 (ball_subset_closedBall x₂.2)
  set r : ℝ := ‖y₂‖
  have hr_nn : 0 ≤ r := norm_nonneg y₂
  have hr1 : r < 1 := mem_ball_zero_iff.mp hy₂
  have hdist_eq : dist x₁ x₂ = Real.artanh r := by
    rw [← dist_poincareBallMobiusIso x₁.2 x₁ x₂, Metric.PoincareBall.dist_eq,
      val_poincareBallMobiusIso_apply, val_poincareBallMobiusIso_apply,
      realBallMobius_self, dist_zero_left, norm_zero, zero_pow two_ne_zero, sub_zero, one_mul]
    have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
    have hsinh : Real.sinh (Real.artanh r) = r / Real.sqrt (1 - r ^ 2) := Real.sinh_artanh hr_mem
    rw [← hsinh, Real.arsinh_sinh]
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hy₂0 : y₂ = 0 := norm_eq_zero.mp hr0.symm
    have hx₁₂ : x₂.1 = x₁.1 := by rw [← hφy₂, hy₂0, realBallMobius_zero_right]
    rw [hx₁₂, sub_self, abs_zero, hdist_eq, ← hr0, Real.artanh_zero, mul_zero]
  · set e : En := r⁻¹ • y₂
    have he : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_nn, inv_mul_cancel₀ hr_pos.ne']
    have hre : r • e = y₂ := smul_inv_smul₀ hr_pos.ne' y₂
    have hte_ball : ∀ t ∈ Icc 0 r, t • e ∈ ball (0 : En) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, he, mul_one]
      exact ht.2.trans_lt hr1
    let z : ℝ → En := fun t ↦ realBallMobius x₁.1 (t • e)
    have hz_ball : ∀ t ∈ Icc 0 r, z t ∈ ball (0 : En) 1 := fun t ht ↦
      mapsTo_ball_realBallMobius x₁.2 (hte_ball t ht)
    have hupper : ∀ {w : En → ℝ},
        DifferentiableOn ℝ w (ball 0 1) →
        (∀ y ∈ ball (0 : En) 1, w y ∈ Ioo (-1 : ℝ) 1) →
        (∀ y ∈ ball (0 : En) 1, ‖gradient w y‖ ≤ C * (1 - w y ^ 2) / (1 - ‖y‖ ^ 2)) →
        Real.artanh (w x₂.1) - Real.artanh (w x₁.1) ≤ C * dist x₁ x₂ := by
      intro w hw_diff hw_bdd hw_grad
      let G : ℝ → ℝ := fun t ↦ Real.artanh (w (z t)) - C * Real.artanh t
      have hz_cont : ContinuousOn z (Icc 0 r) :=
        (contDiffOn_realBallMobius_closedBall (k := 1) x₁.2).continuousOn.comp
          (by fun_prop) fun t ht ↦ ball_subset_closedBall (hte_ball t ht)
      have hG_cont : ContinuousOn G (Icc 0 r) := by
        have hwz_cont : ContinuousOn (fun t ↦ w (z t)) (Icc 0 r) :=
          hw_diff.continuousOn.comp hz_cont hz_ball
        have ha_cont : ContinuousOn Real.artanh (Icc 0 r) :=
          Real.continuousOn_artanh.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hr1⟩
        exact (Real.continuousOn_artanh.comp hwz_cont fun t ht ↦ hw_bdd _ (hz_ball t ht)).sub
          (continuousOn_const.mul ha_cont)
      have hG_deriv : ∀ t ∈ Ioo 0 r,
          HasDerivAt G
            ((1 - w (z t) ^ 2)⁻¹ * ⟪gradient w (z t), fderiv ℝ (realBallMobius x₁.1) (t • e) e⟫ -
              C * (1 - t ^ 2)⁻¹) t := by
        intro t ⟨ht0, htr⟩
        have ht1 : t < 1 := htr.trans hr1
        have hte := hte_ball t ⟨ht0.le, htr.le⟩
        have hzt := hz_ball t ⟨ht0.le, htr.le⟩
        have hd_ray : HasDerivAt (fun s : ℝ ↦ s • e) e t := by
          simpa only [one_smul] using (hasDerivAt_id' t).smul_const e
        have hd_mob : HasDerivAt z (fderiv ℝ (realBallMobius x₁.1) (t • e) e) t := by
          change HasDerivAt (realBallMobius x₁.1 ∘ fun s : ℝ ↦ s • e) _ t
          exact (differentiableAt_realBallMobius x₁.2
            (ball_subset_closedBall hte)).hasFDerivAt.comp_hasDerivAt t hd_ray
        have hd_w : DifferentiableAt ℝ w (z t) :=
          hw_diff.differentiableAt (isOpen_ball.mem_nhds hzt)
        have hd_wz : HasDerivAt (fun s : ℝ ↦ w (z s))
            ⟪gradient w (z t), fderiv ℝ (realBallMobius x₁.1) (t • e) e⟫ t := by
          change HasDerivAt (w ∘ z) _ t
          simpa only [toDual_apply_apply] using
            hd_w.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hd_mob
        have hd_lhs : HasDerivAt (fun s : ℝ ↦ Real.artanh (w (z s)))
            ((1 - w (z t) ^ 2)⁻¹ * ⟪gradient w (z t), fderiv ℝ (realBallMobius x₁.1) (t • e) e⟫)
            t :=
          hd_wz.artanh (hw_bdd _ hzt)
        have hd_rhs : HasDerivAt (fun s : ℝ ↦ C * Real.artanh s) (C * (1 - t ^ 2)⁻¹) t :=
          (Real.hasDerivAt_artanh ⟨by linarith, ht1⟩).const_mul C
        exact hd_lhs.sub hd_rhs
      have hanti : AntitoneOn G (Icc 0 r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hG_cont ?_ ?_
        · rw [interior_Icc]
          exact fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ⟨ht0, htr⟩
          rw [(hG_deriv t ⟨ht0, htr⟩).deriv]
          have ht1 : t < 1 := htr.trans hr1
          have hte := hte_ball t ⟨ht0.le, htr.le⟩
          have hzt := hz_ball t ⟨ht0.le, htr.le⟩
          have hwt := hw_bdd _ hzt
          have h1x2 : 0 < 1 - ‖x₁.1‖ ^ 2 := x₁.one_sub_norm_sq_pos
          have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
          have h1z2 : 0 < 1 - ‖z t‖ ^ 2 := by
            have hz1 : ‖z t‖ < 1 := mem_ball_zero_iff.mp hzt
            nlinarith [norm_nonneg (z t)]
          have h1w2 : 0 < 1 - w (z t) ^ 2 := by nlinarith [hwt.1, hwt.2]
          have hden := realBallMobiusDenom_pos_of_mem_ball_closedBall x₁.2
            (ball_subset_closedBall hte)
          set w' := fderiv ℝ (realBallMobius x₁.1) (t • e) e
          have hw'_norm_sq :
              ‖w'‖ ^ 2 = ((1 - ‖x₁.1‖ ^ 2) / realBallMobiusDenom x₁.1 (t • e)) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq,
              inner_fderiv_realBallMobius x₁.2 (ball_subset_closedBall hte) e e,
              real_inner_self_eq_norm_sq, he, one_pow, mul_one]
          have hw'_norm : ‖w'‖ = (1 - ‖z t‖ ^ 2) / (1 - t ^ 2) := by
            have h1 : ‖w'‖ = (1 - ‖x₁.1‖ ^ 2) / realBallMobiusDenom x₁.1 (t • e) := by
              rw [← sq_eq_sq₀ (norm_nonneg w') (by positivity), hw'_norm_sq]
            have h2 := one_sub_norm_realBallMobius_sq_of_mem_ball_closedBall x₁.2
              (ball_subset_closedBall hte)
            change 1 - ‖z t‖ ^ 2 =
              (1 - ‖x₁.1‖ ^ 2) * (1 - ‖t • e‖ ^ 2) / realBallMobiusDenom x₁.1 (t • e) at h2
            rw [norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one] at h2
            rw [h1, h2]
            field_simp [h1t2.ne', hden.ne']
          have hinner_le : ⟪gradient w (z t), w'⟫ ≤ C * (1 - w (z t) ^ 2) / (1 - t ^ 2) := by
            calc ⟪gradient w (z t), w'⟫
                ≤ ‖gradient w (z t)‖ * ‖w'‖ := real_inner_le_norm _ _
              _ ≤ (C * (1 - w (z t) ^ 2) / (1 - ‖z t‖ ^ 2)) * ((1 - ‖z t‖ ^ 2) / (1 - t ^ 2)) :=
                  mul_le_mul (hw_grad (z t) hzt) hw'_norm.le (norm_nonneg w')
                    (div_nonneg (mul_nonneg hC h1w2.le) h1z2.le)
              _ = C * (1 - w (z t) ^ 2) / (1 - t ^ 2) := by
                  field_simp [h1z2.ne', h1t2.ne']
          have hterm :
              (1 - w (z t) ^ 2)⁻¹ * ⟪gradient w (z t), w'⟫ ≤ C * (1 - t ^ 2)⁻¹ := by
            have hmul := mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr h1w2.le)
            refine hmul.trans_eq ?_
            field_simp [h1w2.ne', h1t2.ne']
          linarith
      have hGr := hanti ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos.le
      dsimp only [G, z] at hGr
      rw [hre, hφy₂, zero_smul, realBallMobius_zero_right, Real.artanh_zero, mul_zero,
        sub_zero] at hGr
      rw [hdist_eq]
      linarith
    have hpos := hupper hdiff hbdd hgrad
    have hneg := hupper hdiff.neg
      (fun y hy ↦ ⟨by dsimp; linarith [(hbdd y hy).2], by dsimp; linarith [(hbdd y hy).1]⟩)
      (fun y hy ↦ by
        have hy_diff : DifferentiableAt ℝ u y := hdiff.differentiableAt (isOpen_ball.mem_nhds hy)
        have hgrad_neg : gradient (-u) y = -gradient u y := by
          refine HasGradientAt.gradient ?_
          rw [hasGradientAt_iff_hasFDerivAt]
          exact hy_diff.hasGradientAt.hasFDerivAt.neg.congr_fderiv (by ext v; simp)
        rw [hgrad_neg, norm_neg, Pi.neg_apply, neg_sq]
        exact hgrad y hy)
    dsimp only [Pi.neg_apply] at hneg
    rw [Real.artanh_neg_eq_neg_artanh, Real.artanh_neg_eq_neg_artanh] at hneg
    rw [abs_sub_comm]
    exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Poincaré-ball contraction from `Metric.PoincareBall (EuclideanSpace ℝ (Fin n))` to
`Metric.PoincareBall (EuclideanSpace ℝ (Fin 2))` for any differentiable `u : 𝔹ⁿ → (-1, 1)`
satisfying `‖gradient u z‖ ≤ C * (1 - u z ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem poincareBallDist_le_mul_of_gradient_bound {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : DifferentiableOn ℝ u (ball 0 1))
    (hbdd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u z ∈ Ioo (-1 : ℝ) 1)
    (hgrad : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient u z‖ ≤ C * (1 - u z ^ 2) / (1 - ‖z‖ ^ 2))
    (x₁ x₂ : Metric.PoincareBall (EuclideanSpace ℝ (Fin n))) :
    dist
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (u x₁.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₁.1 x₁.2)⟩)
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (u x₂.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₂.1 x₂.2)⟩) ≤
    C * dist x₁ x₂ := by
  rw [poincareBallDist_single_two_eq_abs_artanh (hbdd x₁.1 x₁.2) (hbdd x₂.1 x₂.2)]
  exact abs_artanh_sub_artanh_le_mul_poincareBallDist_of_gradient_bound hC hdiff hbdd hgrad x₁ x₂

end Papers.arxiv_2111_02618
