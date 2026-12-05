module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.Caccioppoli

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Liouville Comparison Theorems (`Theorems 1--6`)

This module formalizes the concentric cutoff capacity finiteness bound and Theorems 1--6
of `arXiv:2106.08866v1` for entire solutions `(u, v)` of
`Lu + |u|^{q-1}u \le Lv + |v|^{q-1}v` on `\mathbb{R}^n` with `q > 0` and `q > 1`.

## Main declarations

* `Papers.arxiv_2106_08866.radialShellCutoff`,
  `Papers.arxiv_2106_08866.isCapAdmissible_radialShellCutoff`,
  `Papers.arxiv_2106_08866.norm_sq_wgf_radialShellCutoff_le`: concentric annular cutoff,
  capacity admissibility, and weighted gradient estimate under coefficient decay `(11)`.
* `Papers.arxiv_2106_08866.eCondenserCap_concentric_lt_top`: finiteness of concentric `(L, p)`
  condenser capacities for locally bounded nonnegative elliptic coefficients.
* `Papers.arxiv_2106_08866.theorem_1`, `Papers.arxiv_2106_08866.theorem_2`: Liouville
  comparison principles for `q > 0` (`\liminf \mathrm{cap}_{L,2} < \infty` and
  `\sigma \ge n - 2`).
* `Papers.arxiv_2106_08866.theorem_3`, `Papers.arxiv_2106_08866.theorem_4`: Liouville
  comparison principles for `q > 1` (`\liminf \mathrm{cap}_{L,p} < \infty` and
  `1 < q < n / (n - \sigma - 2)`).
* `Papers.arxiv_2106_08866.theorem_5`, `Papers.arxiv_2106_08866.theorem_6`: two-scale
  Liouville comparison principles covering the critical exponent `q = n / (n - \sigma - 2)`.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Sections 2--3 (Theorems 1--6
  and their proofs).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Concentric cutoffs, capacity finiteness, and annular gradient bounds -/

/-- Piecewise-linear radial cutoff on `E n` equal to `1` on `closedBall 0 r` and `0` outside
`ball 0 R`. -/
@[expose] def radialShellCutoff {n : ℕ} (r R : ℝ) (x : E n) : ℝ :=
  max 0 (min 1 ((R - ‖x‖) / (R - r)))

/-- Definitional equality unfolding `radialShellCutoff`. -/
theorem radialShellCutoff_def {n : ℕ} (r R : ℝ) (x : E n) :
    radialShellCutoff r R x = max 0 (min 1 ((R - ‖x‖) / (R - r))) :=
  rfl

/-- `radialShellCutoff r R` is admissible for the concentric condenser
`(closedBall 0 r, (ball 0 R)ᶜ)` whenever `r < R`. -/
theorem isCapAdmissible_radialShellCutoff {n : ℕ} {r R : ℝ} (hrR : r < R) :
    IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ (radialShellCutoff r R) := by
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hlip : LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.2 hRr.le⟩ (radialShellCutoff (n := n) r R) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    set u := (R - ‖x‖) / (R - r)
    set v := (R - ‖y‖) / (R - r)
    have hmin : |min (1 : ℝ) u - min (1 : ℝ) v| ≤ |u - v| := by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.2 hv)]
        exact le_trans (sub_le_sub_right hu v) (le_abs_self _)
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.2 hu), neg_sub]
        exact le_trans (sub_le_sub_right hv u) (abs_sub_comm u v ▸ le_abs_self _)
      · rw [min_eq_right hu, min_eq_right hv]
    have hmax : |radialShellCutoff r R x - radialShellCutoff r R y| ≤
        |min (1 : ℝ) u - min (1 : ℝ) v| := by
      simp only [radialShellCutoff, u, v]
      rw [max_comm (0 : ℝ) (min 1 u), max_comm (0 : ℝ) (min 1 v)]
      exact abs_max_sub_max_le_abs (min 1 u) (min 1 v) (0 : ℝ)
    calc |radialShellCutoff r R x - radialShellCutoff r R y|
        ≤ |min (1 : ℝ) u - min (1 : ℝ) v| := hmax
      _ ≤ |u - v| := hmin
      _ = (R - r)⁻¹ * |‖y‖ - ‖x‖| := by
          have heq : u - v = (‖y‖ - ‖x‖) / (R - r) := by simp only [u, v]; ring
          rw [heq, abs_div, abs_of_pos hRr, div_eq_inv_mul]
      _ ≤ (R - r)⁻¹ * dist x y :=
          mul_le_mul_of_nonneg_left (dist_comm x y ▸ abs_norm_sub_norm_le y x) (inv_nonneg.2 hRr.le)
  refine ⟨fun _ _ ↦ ⟨_, hlip.lipschitzOnWith⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hge : 1 ≤ (R - ‖x‖) / (R - r) := (one_le_div hRr).2 (by linarith)
    simp [radialShellCutoff, min_eq_left hge]
  · intro x hx
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    have hle : (R - ‖x‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRr.le
    simp [radialShellCutoff, max_eq_left (le_trans (min_le_right _ _) hle)]
  · exact fun _ ↦ le_max_left _ _
  · exact fun _ ↦ max_le zero_le_one (min_le_left _ _)

private theorem differentiableAt_norm_of_ne' {n : ℕ} {x : E n} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E n ↦ ‖y‖) x := by
  have h : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  rw [h]
  exact (hasStrictFDerivAt_norm_sq x).differentiableAt.sqrt
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)).ne'

private theorem norm_fderiv_norm_le' {n : ℕ} {x : E n} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E n ↦ ‖y‖) x‖ ≤ 1 := by
  have h : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  have hd : HasFDerivAt (fun y : E n ↦ ‖y‖)
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    h ▸ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)).ne'
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg x), one_mul]
  have hcs : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos (by positivity), abs_of_pos two_pos]
  calc 1 / (2 * ‖x‖) * (2 * |⟪x, v⟫_ℝ|)
      = ‖x‖⁻¹ * |⟪x, v⟫_ℝ| := by field_simp [hx_pos.ne']
    _ ≤ ‖x‖⁻¹ * (‖x‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
    _ = ‖v‖ := by field_simp [hx_pos.ne']

private theorem sum_fderiv_sq_radialShellCutoff_le {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : E n) R \ ball (0 : E n) r →
      ∑ i : Fin n,
        (fderiv ℝ (radialShellCutoff r R) x (EuclideanSpace.single i 1)) ^ 2 ≤
          (n : ℝ) * (R - r)⁻¹ ^ 2 := by
  have hs₁ : (sphere (0 : E n) r)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hr.ne')
  have hs₂ : (sphere (0 : E n) R)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) (hr.trans hrR).ne')
  filter_upwards [hs₁, hs₂] with x hx_sr hx_sR hx_ann
  have hlt_R : ‖x‖ < R := mem_ball_zero_iff.1 hx_ann.1
  have hge_r : r ≤ ‖x‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hx_ann.2)
  have hgt_r : r < ‖x‖ := lt_of_le_of_ne hge_r fun h ↦ hx_sr (mem_sphere_zero_iff_norm.2 h.symm)
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans hgt_r)
  have hRr : 0 < R - r := sub_pos.2 hrR
  let g : E n → ℝ := fun y ↦ (R - ‖y‖) / (R - r)
  have hev : radialShellCutoff (n := n) r R =ᶠ[𝓝 x] g := by
    refine eventuallyEq_iff_exists_mem.2
      ⟨ball (0 : E n) R \ closedBall (0 : E n) r,
        (isOpen_ball.sdiff isClosed_closedBall).mem_nhds
          ⟨mem_ball_zero_iff.2 hlt_R, by simpa [mem_closedBall_zero_iff] using hgt_r⟩,
        fun y hy ↦ ?_⟩
    have hy1 : (R - ‖y‖) / (R - r) ≤ 1 := (div_le_one hRr).2
      (by linarith [show r < ‖y‖ by simpa [mem_closedBall_zero_iff] using hy.2])
    have hy0 : 0 ≤ (R - ‖y‖) / (R - r) := div_nonneg (by linarith [mem_ball_zero_iff.1 hy.1]) hRr.le
    simp [radialShellCutoff, g, min_eq_right hy1, max_eq_right hy0]
  have hg_norm : ‖fderiv ℝ g x‖ ≤ (R - r)⁻¹ := by
    have hderiv : fderiv ℝ g x = (-(R - r)⁻¹) • fderiv ℝ (fun y : E n ↦ ‖y‖) x := by
      have h1 : g = fun y : E n ↦ (R - r)⁻¹ * R + (-(R - r)⁻¹) * ‖y‖ := by ext y; ring
      rw [h1, fderiv_const_add, fderiv_const_mul (differentiableAt_norm_of_ne' hx0)]
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hRr)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hRr.le) (norm_fderiv_norm_le' hx0)
  have hcomp (i : Fin n) :
      (fderiv ℝ (radialShellCutoff r R) x (EuclideanSpace.single i 1)) ^ 2 ≤ (R - r)⁻¹ ^ 2 := by
    rw [hev.fderiv_eq, ← sq_abs]
    have hi : |fderiv ℝ g x (EuclideanSpace.single i 1)| ≤ (R - r)⁻¹ := by
      calc |fderiv ℝ g x (EuclideanSpace.single i 1)|
          ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm (fderiv ℝ g x) (EuclideanSpace.single i 1)
        _ ≤ (R - r)⁻¹ * 1 := mul_le_mul hg_norm (by simp [PiLp.norm_single])
            (norm_nonneg _) (inv_nonneg.2 hRr.le)
        _ = (R - r)⁻¹ := mul_one _
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc ∑ i : Fin n, (fderiv ℝ (radialShellCutoff r R) x (EuclideanSpace.single i 1)) ^ 2
      ≤ ∑ _i : Fin n, (R - r)⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
    _ = (n : ℝ) * (R - r)⁻¹ ^ 2 := by simp

private theorem energyDensity_le_frobenius_mul' {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (ξ : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j) ≤
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) * (∑ i : Fin n, ξ i ^ 2) := by
  have hX0 : 0 ≤ ∑ i : Fin n, ξ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq hX0, ← Real.sqrt_mul hA0]
  refine Real.le_sqrt_of_sq_le ?_
  have hpair : (∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j) ^ 2 =
      (∑ p : Fin n × Fin n, a x p.1 p.2 * (ξ p.1 * ξ p.2)) ^ 2 := by
    rw [Fintype.sum_prod_type' (fun i j ↦ a x i j * (ξ i * ξ j))]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ a x p.1 p.2) (fun p ↦ ξ p.1 * ξ p.2)
  have hA : (∑ p : Fin n × Fin n, a x p.1 p.2 ^ 2) = ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 :=
    Fintype.sum_prod_type' (fun i j ↦ a x i j ^ 2)
  have hX : (∑ p : Fin n × Fin n, (ξ p.1 * ξ p.2) ^ 2) = (∑ i : Fin n, ξ i ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type' (fun i j ↦ (ξ i * ξ j) ^ 2), sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hpair, hA, hX] at hcs
  exact hcs

/-- Finiteness of `(L, p)`-capacity on concentric ball condensers `(closedBall 0 r, (ball 0 R)ᶜ)`
for any `p > 0` and `0 < r < R`, using local boundedness of `a`. -/
theorem eCondenserCap_concentric_lt_top {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {p r R : ℝ} (hp : 0 < p) (hr : 0 < r) (hrR : r < R) :
    eCondenserCap a p (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ < ⊤ := by
  let φ := radialShellCutoff (n := n) r R
  have hadm := isCapAdmissible_radialShellCutoff (n := n) hrR
  obtain ⟨M₀, hM₀⟩ := ha.locallyBounded (closedBall (0 : E n) R) (isCompact_closedBall (0 : E n) R)
  let M : ℝ := (n : ℝ) * max M₀ 0 * ((n : ℝ) * (R - r)⁻¹ ^ 2)
  have hM0 : 0 ≤ M := by positivity
  have hint_le : ∫⁻ x, capIntegrand a p φ x ≤
      ∫⁻ x, (ball (0 : E n) R).indicator (fun _ ↦ ENNReal.ofReal (M ^ (p / 2))) x := by
    refine lintegral_mono_ae ?_
    filter_upwards [sum_fderiv_sq_radialShellCutoff_le hr hrR,
      weightedGradFun_zero_ae_compl_annulus a hr hrR hadm,
      norm_sq_toEuclideanCLM_sqrtCoeff_ae ha] with x hfd hwg0 hsq
    have hed_eq : energyDensity a φ x = ‖weightedGradFun a φ x‖ ^ 2 := by
      rw [energyDensity_def, weightedGradFun_def, hsq (gradVec φ x)]; rfl
    by_cases hx_ann : x ∈ ball (0 : E n) R \ ball (0 : E n) r
    · rw [indicator_of_mem hx_ann.1, capIntegrand_def]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by rw [hed_eq]; exact sq_nonneg _)
        ?_ (by positivity))
      have hfr : ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ ((n : ℝ) * max M₀ 0) ^ 2 := by
        calc ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (max M₀ 0) ^ 2 := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((hM₀ x (ball_subset_closedBall hx_ann.1) i j).trans (le_max_left _ _)) 2
          _ = ((n : ℝ) * max M₀ 0) ^ 2 := by simp; ring
      have hsqrt : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) ≤ (n : ℝ) * max M₀ 0 :=
        Real.sqrt_le_iff.2 ⟨by positivity, hfr⟩
      simpa only [energyDensity_def] using
        (energyDensity_le_frobenius_mul' a x (fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1))
          ).trans (mul_le_mul hsqrt (hfd hx_ann) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity))
    · have hed0 : energyDensity a φ x = 0 := by rw [hed_eq, hwg0 hx_ann, norm_zero, sq, mul_zero]
      rw [capIntegrand_def, hed0, Real.zero_rpow (half_pos hp).ne', ENNReal.ofReal_zero]
      exact bot_le
  refine lt_of_le_of_lt ((iInf₂_le φ hadm : eCondenserCap a p _ _ ≤ _).trans hint_le) ?_
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top

/-- Annular pointwise bound on `‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2`
under the coefficient decay bound `(11)`. -/
theorem norm_sq_wgf_radialShellCutoff_le {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ R₀ R r₁ r₂ : ℝ} (hA : 0 < A) (hR₀ : R₀ ≤ 2 * R)
    (hbound : ∀ R' : ℝ, R₀ ≤ R' → ∀ x ∈ ball (0 : E n) R' \ ball (0 : E n) (R' / 2),
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ A * R' ^ (-2 * σ))
    (hr₁ : 0 < r₁) (hRr₁ : R ≤ r₁) (hr12 : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : E n) r₂ \ ball (0 : E n) r₁ →
      ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 ≤
        Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ) * (r₂ - r₁)⁻¹ ^ 2 := by
  have h2R_pos : 0 < 2 * R := by linarith
  filter_upwards [sum_fderiv_sq_radialShellCutoff_le hr₁ hr12,
    norm_sq_toEuclideanCLM_sqrtCoeff_ae ha] with x hfd hsq hx_ann
  have hx_big : x ∈ ball (0 : E n) (2 * R) \ ball (0 : E n) ((2 * R) / 2) := by
    refine ⟨ball_subset_ball hr₂R hx_ann.1, fun hx_in ↦ hx_ann.2 ?_⟩
    exact ball_subset_ball (by linarith) hx_in
  have hfr := hbound (2 * R) hR₀ x hx_big
  have hsqrt : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) ≤
      Real.sqrt A * (2 * R) ^ (-σ) := by
    refine (Real.sqrt_le_sqrt hfr).trans_eq ?_
    rw [Real.sqrt_mul hA.le]
    congr 1
    rw [← Real.sqrt_sq (Real.rpow_nonneg h2R_pos.le (-σ)), ← Real.rpow_natCast ((2 * R) ^ (-σ)),
      ← Real.rpow_mul h2R_pos.le]
    congr 2; norm_num; ring
  have hed : ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 =
      energyDensity a (radialShellCutoff r₁ r₂) x := by
    rw [weightedGradFun_def, energyDensity_def, hsq (gradVec _ x)]; rfl
  rw [hed, energyDensity_def]
  calc ∑ i : Fin n, ∑ j : Fin n, a x i j *
          (fderiv ℝ (radialShellCutoff r₁ r₂) x (EuclideanSpace.single i 1)) *
          (fderiv ℝ (radialShellCutoff r₁ r₂) x (EuclideanSpace.single j 1))
      ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) *
          ∑ i : Fin n, (fderiv ℝ (radialShellCutoff r₁ r₂) x (EuclideanSpace.single i 1)) ^ 2 :=
        energyDensity_le_frobenius_mul' a x
          (fun i ↦ fderiv ℝ (radialShellCutoff r₁ r₂) x (EuclideanSpace.single i 1))
    _ ≤ (Real.sqrt A * (2 * R) ^ (-σ)) * ((n : ℝ) * (r₂ - r₁)⁻¹ ^ 2) :=
        mul_le_mul hsqrt (hfd hx_ann) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ) * (r₂ - r₁)⁻¹ ^ 2 := by ring

/-! ### Common monotone ball-integral vanishing helpers and Theorems 1--6 -/

private theorem eq_zero_of_monotoneOn_Ioi_of_le_tendsto_zero {I : ℝ → ℝ}
    (hI_mono : MonotoneOn I (Ioi 0)) (hI_nonneg : ∀ r > 0, 0 ≤ I r) {R : ℕ → ℝ}
    (hR_top : Tendsto R atTop atTop) {b : ℕ → ℝ} (hb : ∀ k, I (R k / 2) ≤ b k)
    (hb_tend : Tendsto b atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) : I r = 0 := by
  have hle : I r ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hb_tend ?_
    filter_upwards [(hR_top.atTop_div_const zero_lt_two).eventually_ge_atTop r] with k hk
    exact (hI_mono hr (hr.trans_le hk) hk).trans (hb k)
  exact le_antisymm hle (hI_nonneg r hr)

private theorem ae_eq_zero_of_setIntegral_ball_eq_zero {n : ℕ} {g : E n → ℝ}
    (hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hg_int : ∀ r : ℝ, 0 < r → IntegrableOn g (ball (0 : E n) r) volume)
    (hg_zero : ∀ r : ℝ, 0 < r → ∫ x in ball (0 : E n) r, g x = 0) :
    g =ᵐ[volume] 0 := by
  have hball_null : ∀ k : ℕ, volume {x ∈ ball (0 : E n) ((k : ℝ) + 1) | g x ≠ 0} = 0 := by
    intro k
    have hae : g =ᵐ[volume.restrict (ball (0 : E n) ((k : ℝ) + 1))] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hg_nonneg)
        (hg_int ((k : ℝ) + 1) (by positivity))).1 (hg_zero ((k : ℝ) + 1) (by positivity))
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hae
    convert hae using 2
    ext x
    simp
  have hsub :
      {x : E n | g x ≠ 0} ⊆ ⋃ k : ℕ, {x ∈ ball (0 : E n) ((k : ℝ) + 1) | g x ≠ 0} := by
    intro x hx
    refine mem_iUnion.2 ⟨Nat.floor ‖x‖, ?_, hx⟩
    rw [mem_ball_zero_iff]
    exact Nat.lt_floor_add_one ‖x‖
  exact ae_iff.2 (measure_mono_null hsub (measure_iUnion_null hball_null))

private theorem ball_sdiff_div_two_eq {n : ℕ} {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball (0 : E n) R) volume) :
    ∫ x in ball (0 : E n) R \ ball (0 : E n) (R / 2), f x =
      (∫ x in ball (0 : E n) R, f x) - ∫ x in ball (0 : E n) (R / 2), f x :=
  setIntegral_sdiff measurableSet_ball hf (ball_subset_ball (half_lt_self hR).le)

/-- **Theorem 1** (`\label{thm1}`): for `q > 0`, if `\liminf_{R \to \infty} \mathrm{cap}_{L,2}
(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) < \infty`, then every entire
solution `(u, v)` of `Lu + |u|^{q-1}u \le Lv + |v|^{q-1}v` satisfying `u \ge v` a.e. obeys
`u = v` a.e. (generalizing the paper's `n \ge 2` standing assumption to all `n : \mathbb{N}`). -/
theorem theorem_1 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q)
    (hcap : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
      Filter.atTop < ⊤)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  let M : ℝ := (Filter.liminf (fun R : ℝ ↦
    eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
      Filter.atTop).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hlim_lt : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) Filter.atTop <
      ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hcap.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (lt_add_one _)
  obtain ⟨R, _, hR_top, hR_ge, hR_lt⟩ := exists_seq_lt_of_liminf_lt hlim_lt
  have hR_pos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (hR_ge k)
  have hcap_le (k : ℕ) :
      condenserCap a 2 (closedBall (0 : E n) (R k / 2)) (ball (0 : E n) (R k))ᶜ ≤ M := by
    rw [condenserCap_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_pos.le (hR_lt k).le
  let hInt (x : E n) : ℝ :=
    wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + 1) ^ (-2 : ℝ)
  let iInt (x : E n) : ℝ :=
    (signedRpow q (u x) - signedRpow q (v x)) * (max (u x - v x) 0 + 1) ^ (-1 : ℝ)
  let H (r : ℝ) : ℝ := ∫ x in ball (0 : E n) r, hInt x
  let I (r : ℝ) : ℝ := ∫ x in ball (0 : E n) r, iInt x
  have hh_nonneg : ∀ x : E n, 0 ≤ hInt x := fun x ↦
    mul_nonneg (wLqLocEnergyDensity_nonneg _ x)
      (Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0]) _)
  have hi_nonneg : ∀ᵐ x ∂volume, 0 ≤ iInt x := huv.mono fun x hx ↦
    mul_nonneg (sub_nonneg.2 (monotone_signedRpow hq hx))
      (Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0]) _)
  have hH_mono : MonotoneOn H (Ioi 0) := fun r₁ _ r₂ _ hle ↦
    setIntegral_mono_set (caccioppoli_q_gt_zero_integrable_H u v one_pos r₂)
      (Eventually.of_forall hh_nonneg) (ball_subset_ball hle).eventuallySubset
  have hI_mono : MonotoneOn I (Ioi 0) := fun r₁ _ r₂ _ hle ↦
    setIntegral_mono_set (caccioppoli_q_gt_zero_integrable_I hq u v one_pos r₂)
      (ae_restrict_of_ae hi_nonneg) (ball_subset_ball hle).eventuallySubset
  have hcacc (k : ℕ) := caccioppoli_q_gt_zero ha hq hsol huv (hR_pos k) one_pos
    (eCondenserCap_concentric_lt_top ha two_pos (half_pos (hR_pos k)) (half_lt_self (hR_pos k)))
  have hH_vanish : Tendsto (fun k ↦ H (R k) - H (R k / 2)) atTop (𝓝 0) :=
    (tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded hH_mono hR_pos hR_top
      ⟨4 * M, fun k ↦ (hcacc k).1.trans (mul_le_mul_of_nonneg_left (hcap_le k) zero_le_four)⟩).2
  have hI_bd (k : ℕ) :
      I (R k / 2) ≤ 2 * (H (R k) - H (R k / 2)) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    have hdiff :=
      ball_sdiff_div_two_eq (hR_pos k) (caccioppoli_q_gt_zero_integrable_H u v one_pos (R k))
    have h0 : 0 ≤ H (R k) - H (R k / 2) := by
      rw [← hdiff]
      exact setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ hh_nonneg x
    refine (hcacc k).2.trans ?_
    rw [show ∫ x in ball (0 : E n) (R k) \ ball (0 : E n) (R k / 2), hInt x =
      H (R k) - H (R k / 2) from hdiff]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (condenserCap_nonneg _ _ _ _) (hcap_le k) (by norm_num))
      (mul_nonneg zero_le_two (Real.rpow_nonneg h0 _))
  have hb_tend :
      Tendsto (fun k ↦ 2 * (H (R k) - H (R k / 2)) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ (H (R k) - H (R k / 2)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have ht :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
          hH_vanish
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using ht
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hrpow).mul
      (tendsto_const_nhds (x := M ^ (1 / 2 : ℝ)))
    simpa using ht
  have hI_zero : ∀ r : ℝ, 0 < r → I r = 0 := fun r hr ↦
    eq_zero_of_monotoneOn_Ioi_of_le_tendsto_zero hI_mono
      (fun s _ ↦ integral_nonneg_of_ae (ae_restrict_of_ae hi_nonneg)) hR_top hI_bd hb_tend hr
  have hae_i := ae_eq_zero_of_setIntegral_ball_eq_zero hi_nonneg
    (fun r _ ↦ caccioppoli_q_gt_zero_integrable_I hq u v one_pos r) hI_zero
  filter_upwards [hae_i] with x hx
  have hpos : 0 < (max (u x - v x) 0 + 1) ^ (-1 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [le_max_right (u x - v x) 0]) (-1)
  have hsub0 : signedRpow q (u x) - signedRpow q (v x) = 0 :=
    (mul_eq_zero.1 hx).resolve_right hpos.ne'
  exact (signedRpow_eq_iff hq (u x) (v x)).1 (sub_eq_zero.1 hsub0)

/-- **Theorem 2** (`\label{thm2}`): for `n \ge 2`, `q > 0`, and coefficients satisfying `(11)`
with `A > 0` and `\sigma \ge n - 2`, any entire solution `(u, v)` with `u \ge v` a.e. obeys
`u = v` a.e. -/
theorem theorem_2 {n : ℕ} (hn : 2 ≤ n) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q A σ : ℝ} (hq : 0 < q) (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ : (n : ℝ) - 2 ≤ σ)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v :=
  theorem_1 ha hq (@proposition_3 n ⟨by omega⟩ a ha A σ hA hdec hσ) hsol huv

/-- **Theorem 3** (`\label{thm3}`): for `q > 1`, `\nu \in (0, 1) \cap (0, q - 1)`, and
`p = 2(q - \nu) / (q - 1)`, if `\liminf_{R \to \infty} \mathrm{cap}_{L,p}(\overline{B}_{R/2},
\mathbb{R}^n \setminus B_R; \mathbb{R}^n) < \infty`, then any entire solution `(u, v)` with
`u \ge v` a.e. obeys `u = v` a.e. (generalizing the paper's `n \ge 2` assumption to all
`n : \mathbb{N}`). -/
theorem theorem_3 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q ν : ℝ} (hq : 1 < q) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hνq : ν < q - 1)
    (hcap : let p := 2 * (q - ν) / (q - 1)
      Filter.liminf (fun R : ℝ ↦
        eCondenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
        Filter.atTop < ⊤)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  let p := 2 * (q - ν) / (q - 1)
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  have hp2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp2p_pos : 0 < (p - 2) / p := div_pos (by linarith) hp_pos
  have hpq : p * (q - 1) / 2 = q - ν := by dsimp only [p]; field_simp [sub_ne_zero.2 hq.ne']
  have hqn_pos : 0 < q - ν := by linarith
  obtain ⟨c₃, c₄, hc₃, hc₄, hcacc⟩ := caccioppoli_q_gt_one (n := n) hq hν0 hν1 hνq
  let M : ℝ := (Filter.liminf (fun R : ℝ ↦
    eCondenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) Filter.atTop).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hlim_lt : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) Filter.atTop <
      ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hcap.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (lt_add_one _)
  obtain ⟨R, _, hR_top, hR_ge, hR_lt⟩ := exists_seq_lt_of_liminf_lt hlim_lt
  have hR_pos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (hR_ge k)
  have hcap_le (k : ℕ) :
      condenserCap a p (closedBall (0 : E n) (R k / 2)) (ball (0 : E n) (R k))ᶜ ≤ M := by
    rw [condenserCap_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_pos.le (hR_lt k).le
  let jInt (x : E n) : ℝ := (max (u x - v x) 0) ^ (p * (q - 1) / 2)
  let J (r : ℝ) : ℝ := ∫ x in ball (0 : E n) r, jInt x
  have hj_nonneg : ∀ x : E n, 0 ≤ jInt x := fun x ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hJ_mono : MonotoneOn J (Ioi 0) := fun r₁ _ r₂ _ hle ↦
    setIntegral_mono_set (caccioppoli_q_gt_one_integrable hq hν0 hνq u v r₂)
      (Eventually.of_forall hj_nonneg) (ball_subset_ball hle).eventuallySubset
  have hcacc_k (k : ℕ) := hcacc a ha u v hsol huv (R k) (hR_pos k)
    (eCondenserCap_concentric_lt_top ha hp_pos (half_pos (hR_pos k)) (half_lt_self (hR_pos k)))
  have hJ_vanish : Tendsto (fun k ↦ J (R k) - J (R k / 2)) atTop (𝓝 0) :=
    (tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded hJ_mono hR_pos hR_top
      ⟨c₄ * M, fun k ↦ (hcacc_k k).2.trans (mul_le_mul_of_nonneg_left (hcap_le k) hc₄.le)⟩).2
  have hJ_bd (k : ℕ) : J (R k / 2) ≤
      c₃ * M ^ (2 / p) * (J (R k) - J (R k / 2)) ^ ((p - 2) / p) := by
    have hdiff :=
      ball_sdiff_div_two_eq (hR_pos k) (caccioppoli_q_gt_one_integrable hq hν0 hνq u v (R k))
    have h0 : 0 ≤ J (R k) - J (R k / 2) := by
      rw [← hdiff]
      exact setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ hj_nonneg x
    refine (hcacc_k k).1.trans ?_
    rw [show ∫ x in ball (0 : E n) (R k) \ ball (0 : E n) (R k / 2), jInt x =
      J (R k) - J (R k / 2) from hdiff]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (condenserCap_nonneg _ _ _ _) (hcap_le k) (by positivity)) hc₃.le)
      (Real.rpow_nonneg h0 _)
  have hb_tend : Tendsto (fun k ↦
      c₃ * M ^ (2 / p) * (J (R k) - J (R k / 2)) ^ ((p - 2) / p)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := c₃ * M ^ (2 / p))).mul
      ((Real.continuous_rpow_const hp2p_pos.le).continuousAt.tendsto.comp hJ_vanish)
    simpa [Real.zero_rpow hp2p_pos.ne'] using ht
  have hJ_zero : ∀ r : ℝ, 0 < r → J r = 0 := fun r hr ↦
    eq_zero_of_monotoneOn_Ioi_of_le_tendsto_zero hJ_mono
      (fun s _ ↦ setIntegral_nonneg measurableSet_ball fun x _ ↦ hj_nonneg x)
      hR_top hJ_bd hb_tend hr
  have hae_j := ae_eq_zero_of_setIntegral_ball_eq_zero (Eventually.of_forall hj_nonneg)
    (fun r _ ↦ caccioppoli_q_gt_one_integrable hq hν0 hνq u v r) hJ_zero
  filter_upwards [hae_j, huv] with x hxj hx_le
  have h0 : max (u x - v x) 0 = 0 := by
    by_contra hne
    have hpos : 0 < max (u x - v x) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (p * (q - 1) / 2)).ne' hxj
  rw [max_eq_right_iff] at h0
  linarith

/-- **Theorem 4** (`\label{thm4}`): for `n \ge 2`, coefficients satisfying `(11)` with `A > 0`
and `-2 < \sigma < n - 2`, and `1 < q < n / (n - \sigma - 2)`, any entire solution `(u, v)` with
`u \ge v` a.e. obeys `u = v` a.e. -/
theorem theorem_4 {n : ℕ} (hn : 2 ≤ n) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q A σ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ_low : -2 < σ) (hσ_high : σ < (n : ℝ) - 2)
    (hq_low : 1 < q) (hq_high : q < (n : ℝ) / ((n : ℝ) - σ - 2))
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  have hσ2 : 0 < σ + 2 := by linarith
  have hnσ : 0 < (n : ℝ) - σ - 2 := by linarith
  have hqmul : q * ((n : ℝ) - σ - 2) < n := (lt_div_iff₀ hnσ).1 hq_high
  let νmax : ℝ := ((n : ℝ) - q * ((n : ℝ) - σ - 2)) / (σ + 2)
  have hνmax_pos : 0 < νmax := div_pos (by linarith) hσ2
  let ν : ℝ := (1 / 2 : ℝ) * min 1 (min (q - 1) νmax)
  have hν_pos : 0 < ν := by positivity
  have hν_lt1 : ν < 1 := by dsimp only [ν]; linarith [min_le_left (1 : ℝ) (min (q - 1) νmax)]
  have hν_ltq : ν < q - 1 := by
    dsimp only [ν]
    have hq1 : 0 < q - 1 := sub_pos.2 hq_low
    linarith [(min_le_right (1 : ℝ) _).trans (min_le_left (q - 1) νmax)]
  have hν_le_max : ν ≤ νmax := by
    dsimp only [ν]
    linarith [(min_le_right (1 : ℝ) _).trans (min_le_right (q - 1) νmax)]
  have hq_up : q ≤ ((n : ℝ) - ν * (σ + 2)) / ((n : ℝ) - σ - 2) := by
    rw [le_div_iff₀ hnσ]
    have hmul : ν * (σ + 2) ≤ (n : ℝ) - q * ((n : ℝ) - σ - 2) := (le_div_iff₀ hσ2).1 hν_le_max
    linarith
  exact theorem_3 ha hq_low hν_pos hν_lt1 hν_ltq
    (@proposition_5 n ⟨by omega⟩ a ha A σ q ν hA hdec hσ_low hσ_high hq_low hν_pos hν_lt1
      hν_ltq hq_up) hsol huv

/-- **Theorem 5** (`\label{thm5}`): for `q > 1`, `\nu \in (0, 1) \cap (0, q - 1)`,
`p_1 = 2(q - \nu) / (q - 1)`, and `p_2 = 2q / (q - 1 - \nu)`, if
`\liminf_{R \to \infty} \mathfrak{C}_{L, p_1, p_2}(R) < \infty`, then every entire solution
`(u, v)` with `u \ge v` a.e. obeys `u = v` a.e. (generalizing `n \ge 2` to all `n : \mathbb{N}`). -/
theorem theorem_5 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q ν : ℝ} (hq : 1 < q) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hνq : ν < q - 1)
    (hcap : let p₁ := 2 * (q - ν) / (q - 1)
      let p₂ := 2 * q / (q - 1 - ν)
      Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop < ⊤)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  let p₁ := 2 * (q - ν) / (q - 1)
  let p₂ := 2 * q / (q - 1 - ν)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp₁ : 0 < p₁ := div_pos (by linarith) (by linarith)
  have hp₂ : 0 < p₂ := div_pos (by linarith) (by linarith)
  have hexp₁ : 0 < (1 + ν) / (2 * q) := div_pos (by linarith) (by positivity)
  have hexp₂ : 0 < (2 * q - 1 - ν) / (2 * q) := div_pos (by linarith) (by positivity)
  obtain ⟨c₅, hc₅, hcacc⟩ := caccioppoli_two_scale (n := n) hq hν0 hν1 hνq
  let M : ℝ := (Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hlim_lt : Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hcap.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (lt_add_one _)
  obtain ⟨R, _, hR_top, hR_ge, hR_lt⟩ := exists_seq_lt_of_liminf_lt hlim_lt
  have hR_pos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (hR_ge k)
  have hcap_le (k : ℕ) : realCondenserCapProduct a p₁ p₂ (R k) ≤ M := by
    rw [realCondenserCapProduct_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_pos.le (hR_lt k).le
  let qInt (x : E n) : ℝ := (max (u x - v x) 0) ^ q
  let Q (r : ℝ) : ℝ := ∫ x in ball (0 : E n) r, qInt x
  have hq_nonneg : ∀ x : E n, 0 ≤ qInt x := fun x ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hQ_mono : MonotoneOn Q (Ioi 0) := fun r₁ _ r₂ _ hle ↦
    setIntegral_mono_set (caccioppoli_two_scale_integrable hq u v r₂)
      (Eventually.of_forall hq_nonneg) (ball_subset_ball hle).eventuallySubset
  have hcacc_k (k : ℕ) := hcacc a ha u v hsol huv (R k) (hR_pos k)
    (eCondenserCap_concentric_lt_top ha hp₁ (hR_pos k) (by linarith [hR_pos k]))
    (eCondenserCap_concentric_lt_top ha hp₂ (half_pos (hR_pos k)) (half_lt_self (hR_pos k)))
  let B := (c₅ * M) ^ ((2 * q) / (2 * q - 1 - ν))
  have hQ_seq_bd (k : ℕ) : Q (R k / 2) ≤ B := by
    have h0 : 0 ≤ Q (R k / 2) := setIntegral_nonneg measurableSet_ball fun x _ ↦ hq_nonneg x
    have hle : Q (R k / 2) ^ ((2 * q - 1 - ν) / (2 * q)) ≤ c₅ * M :=
      (hcacc_k k).2.trans (mul_le_mul_of_nonneg_left (hcap_le k) hc₅.le)
    have h2qν : 0 < 2 * q - 1 - ν := by linarith
    have hr :=
      Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hle (div_pos (mul_pos two_pos hq0) h2qν).le
    rw [← Real.rpow_mul h0,
      show ((2 * q - 1 - ν) / (2 * q)) * ((2 * q) / (2 * q - 1 - ν)) = 1 by
        field_simp [h2qν.ne', hq0.ne'],
      Real.rpow_one] at hr
    exact hr
  have hQ_vanish : Tendsto (fun k ↦ Q (R k) - Q (R k / 2)) atTop (𝓝 0) :=
    (tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded hQ_mono hR_pos hR_top ⟨B, hQ_seq_bd⟩).2
  have hQ_bd (k : ℕ) :
      Q (R k / 2) ≤ c₅ * M * (Q (R k) - Q (R k / 2)) ^ ((1 + ν) / (2 * q)) := by
    have hdiff := ball_sdiff_div_two_eq (hR_pos k) (caccioppoli_two_scale_integrable hq u v (R k))
    have h0 : 0 ≤ Q (R k) - Q (R k / 2) := by
      rw [← hdiff]
      exact setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ hq_nonneg x
    refine (hcacc_k k).1.trans ?_
    rw [show ∫ x in ball (0 : E n) (R k) \ ball (0 : E n) (R k / 2), qInt x =
      Q (R k) - Q (R k / 2) from hdiff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcap_le k) hc₅.le) (Real.rpow_nonneg h0 _)
  have hb_tend : Tendsto (fun k ↦ c₅ * M * (Q (R k) - Q (R k / 2)) ^ ((1 + ν) / (2 * q)))
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := c₅ * M)).mul
      ((Real.continuous_rpow_const hexp₁.le).continuousAt.tendsto.comp hQ_vanish)
    simpa [Real.zero_rpow hexp₁.ne'] using ht
  have hQ_zero : ∀ r : ℝ, 0 < r → Q r = 0 := fun r hr ↦
    eq_zero_of_monotoneOn_Ioi_of_le_tendsto_zero hQ_mono
      (fun s _ ↦ setIntegral_nonneg measurableSet_ball fun x _ ↦ hq_nonneg x)
      hR_top hQ_bd hb_tend hr
  have hae_q := ae_eq_zero_of_setIntegral_ball_eq_zero (Eventually.of_forall hq_nonneg)
    (fun r _ ↦ caccioppoli_two_scale_integrable hq u v r) hQ_zero
  filter_upwards [hae_q, huv] with x hxq hx_le
  have h0 : max (u x - v x) 0 = 0 := by
    by_contra hne
    have hpos : 0 < max (u x - v x) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos q).ne' hxq
  rw [max_eq_right_iff] at h0
  linarith

/-- **Theorem 6** (`\label{thm6}`): for `n \ge 2`, coefficients satisfying `(11)` with `A > 0`
and `-2 < \sigma < n - 2`, and critical or subcritical exponent `1 < q \le n / (n - \sigma - 2)`,
any entire solution `(u, v)` with `u \ge v` a.e. obeys `u = v` a.e. -/
theorem theorem_6 {n : ℕ} (hn : 2 ≤ n) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q A σ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ_low : -2 < σ) (hσ_high : σ < (n : ℝ) - 2)
    (hq_low : 1 < q) (hq_high : q ≤ (n : ℝ) / ((n : ℝ) - σ - 2))
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  let ν : ℝ := (1 / 2 : ℝ) * min 1 (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.2 hq_low
  have hν_pos : 0 < ν := by positivity
  have hν_lt1 : ν < 1 := by dsimp only [ν]; linarith [min_le_left (1 : ℝ) (q - 1)]
  have hν_ltq : ν < q - 1 := by dsimp only [ν]; linarith [min_le_right (1 : ℝ) (q - 1)]
  exact theorem_5 ha hq_low hν_pos hν_lt1 hν_ltq
    (@proposition_7 n ⟨by omega⟩ a ha A σ q ν hA hdec
      (Or.inl ⟨hσ_low, hσ_high, hq_low, hq_high, hν_pos, hν_lt1, hν_ltq⟩))
    hsol huv

end Papers.arxiv_2106_08866
