module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09835.CuttingPlane
public import Papers.arxiv_2109_09835.Defs
public import Papers.arxiv_2109_09835.DualOracles
public import Papers.arxiv_2109_09835.Ellipsoid

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fast Projection Algorithm, Dual-to-Primal Conversion, All-$\varepsilon$ Guarantees, and Witnesses

End-to-end formalization of the Fast Projection Method onto smooth convex constraints,
dual-to-primal optimality and feasibility conversion, Ellipsoid instantiation, self-contained
Slater + global-$G$-Lipschitz headline guarantees for all $\varepsilon > 0$ using the exact paper
tolerances $\bar{\varepsilon} = (\varepsilon / (4 m R G))^2$ and
$\tilde{\varepsilon} = \varepsilon^4 / (256 (m R G)^6)$, single-constraint bisection projection,
explicit arithmetic runtime bounds, and joint two-dimensional nonlinear non-vacuity witnesses for
`arXiv:2109.09835v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.approxProjection_of_dual_suboptimality`: dual-to-primal conversion
  bounding $\|\nabla d(\bar{\lambda}) - \nabla d(\lambda_*)\|$,
  $\|\mathbf{h}(\bar{x}) - \mathbf{h}(x^*)\|$, and $-\langle \bar{\lambda}, \mathbf{h}(\bar{x})
  \rangle$, and certifying `IsApproxProjection x0 h (6 * ε) ε xBar`.
* `Papers.arxiv_2109_09835.paperDualTol`, `Papers.arxiv_2109_09835.paperInternalTol`,
  `Papers.arxiv_2109_09835.fastProjectionMethod`,
  `Papers.arxiv_2109_09835.fastProjection_isApproxProjection`,
  `Papers.arxiv_2109_09835.fastProjection_isApproxProjection_dualBox`,
  `Papers.arxiv_2109_09835.fastProjection_ellipsoid_isApproxProjection`,
  `Papers.arxiv_2109_09835.fastProjection_isApproxProjection_of_slater`,
  `Papers.arxiv_2109_09835.fastProjection_ellipsoid_isApproxProjection_of_slater`,
  `Papers.arxiv_2109_09835.fastProjection_ellipsoid_isApproxProjection_local`: main Fast
  Projection Method and unconditional all-$\varepsilon > 0$ guarantees with `paperDualTol` and
  `paperInternalTol` (generic $\theta$-rate cutting-plane, `R0 = R`, Ellipsoid, Slater-based
  self-contained forms, and localized bounded-iterate Lipschitz corollary).
* `Papers.arxiv_2109_09835.singleConstraint_bisect_isApproxProjection`,
  `Papers.arxiv_2109_09835.outerIterBound`, `Papers.arxiv_2109_09835.totalGradCalls`,
  `Papers.arxiv_2109_09835.fastProjWork`, `Papers.arxiv_2109_09835.ellipsoidFastProjWork`,
  `Papers.arxiv_2109_09835.vaidyaFastProjWork`: single-constraint bisection fast projection for
  all $\varepsilon > 0$ and explicit outer-iteration / arithmetic-work complexity expressions.
* `Papers.arxiv_2109_09835.fastProjection_ellipsoid_slater_twoDim_witness`,
  `Papers.arxiv_2109_09835.fastProjection_ellipsoid_twoDim_witness`: joint intended-domain
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` with smooth nonlinear constraints (globally
  $1$-Lipschitz hyperbolic-surface constraints for all $\varepsilon > 0$ under Slater, and
  quadratic constraints).

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):
* `main.tex:658-735`:
  `approxProjection_of_dual_suboptimality`, `norm_dualGrad_sub_le_sqrt_eight_of_global_smooth`.
* `main.tex:602-653`: `paperDualTol`,
  `paperInternalTol`, `fastProjectionMethod`, `fastProjection_isApproxProjection`,
  `fastProjection_isApproxProjection_dualBox`, `fastProjection_ellipsoid_isApproxProjection`,
  `fastProjection_isApproxProjection_of_slater`,
  `fastProjection_ellipsoid_isApproxProjection_of_slater`,
  `fastProjection_ellipsoid_isApproxProjection_local`.
* `main.tex:325-353`, `main.tex:631, 636-638`,
  `appendix.tex:85-147`:
  `singleConstraint_bisect_isApproxProjection`, `outerIterBound`, `totalGradCalls`, `fastProjWork`,
  `ellipsoidFastProjWork`, `vaidyaFastProjWork`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2109_09835

/-! ### 1. Dual-to-Primal Conversion -/

/-- Global-smoothness route for the gradient-to-gap bound: for any globally $(m G^2)$-smooth concave
objective `F` maximized at `lamStar ∈ dualBox m R`, `F lamStar - F lamBar ≤ 4 * beps` implies
`‖gradF lamBar - gradF lamStar‖ ≤ √(8 m G^2 beps)`. -/
theorem norm_dualGrad_sub_le_sqrt_eight_of_global_smooth {m : ℕ} {R G beps : ℝ}
    {F : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lamStar lamBar : EuclideanSpace ℝ (Fin m)} (hconc : ConcaveOn ℝ Set.univ F)
    (hsmooth : TauCeti.HasLipschitzGrad ((m : ℝ) * G ^ 2) (-F) (-gradF))
    (hlamStar : lamStar ∈ dualBox m R) (hmax : IsMaxOn F (dualBox m R) lamStar)
    (hlamBar : lamBar ∈ dualBox m R) (hsub : F lamStar - F lamBar ≤ 4 * beps) :
    ‖gradF lamBar - gradF lamStar‖ ≤ Real.sqrt (8 * (m : ℝ) * G ^ 2 * beps) := by
  refine Real.le_sqrt_of_sq_le ((norm_grad_sub_sq_le_two_mul_sub_of_concave_smooth hconc hsmooth
    (convex_dualBox m R) hlamStar hmax hlamBar).trans ?_)
  exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * ((m : ℝ) * G ^ 2))).trans_eq
    (by ring)

/-- **Dual-to-Primal Optimality and Feasibility Conversion**: converts a `4 * beps`-approximate dual
maximizer `lamBar ∈ dualBox m R` and a `teps`-approximate Lagrangian minimizer `xBar` into:
1. `‖dualGrad x0 h lamBar - dualGrad x0 h lamStar‖ ≤ √(8 m G^2 beps)`;
2. `‖constraintVec h xBar - constraintVec h xStar‖ ≤ √(16 m G^2 beps)`;
3. `-⟪lamBar, constraintVec h xBar⟫_ℝ ≤ 5 * ε`;
4. `IsApproxProjection x0 h (6 * ε) ε xBar`. -/
theorem approxProjection_of_dual_suboptimality {n m : ℕ} {x0 xStar xBar : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lamStar lamBar : EuclideanSpace ℝ (Fin m)}
    {R G ε beps teps : ℝ} (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hm : 0 < m) (hR : 1 ≤ R) (hG : 0 < G) (hteps_le : teps ≤ beps) (hbeps_le : beps ≤ ε)
    (htol : Real.sqrt beps ≤ ε / (4 * (m : ℝ) * R * G))
    (hxStar : xStar ∈ constraintSet h) (hlamStar : lamStar ∈ dualBox m R)
    (hmax : IsMaxOn (dualObj x0 h) (dualBox m R) lamStar)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hlamBar : lamBar ∈ dualBox m R)
    (hdual_sub : dualObj x0 h lamStar - dualObj x0 h lamBar ≤ 4 * beps)
    (hprim_sub : lagrangian x0 h xBar lamBar - dualObj x0 h lamBar ≤ teps)
    (hlip_star : ∀ i, |h i (primalMinimizer x0 h lamBar) - h i xStar| ≤
      G * ‖primalMinimizer x0 h lamBar - xStar‖)
    (hlip_bar : ∀ i, |h i xBar - h i (primalMinimizer x0 h lamBar)| ≤
      G * ‖xBar - primalMinimizer x0 h lamBar‖) :
    ‖dualGrad x0 h lamBar - dualGrad x0 h lamStar‖ ≤ Real.sqrt (8 * (m : ℝ) * G ^ 2 * beps) ∧
    ‖constraintVec h xBar - constraintVec h xStar‖ ≤ Real.sqrt (16 * (m : ℝ) * G ^ 2 * beps) ∧
    -⟪lamBar, constraintVec h xBar⟫_ℝ ≤ 5 * ε ∧
    IsApproxProjection x0 h (6 * ε) ε xBar := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar
  have hlamBar_c := dualBox_subset_dualCone m R hlamBar
  obtain ⟨hprim_eq, hgrad_star⟩ :=
    dualGrad_eq_constraintVec_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar_c hstrong
  have hgrad_sq := norm_dualGrad_sub_sq_le_of_isMaxOn x0 hh_conv (dualBox_subset_dualCone m R)
    (convex_dualBox m R) hlamStar hmax hlamBar hG.le (by simpa only [hprim_eq] using hlip_star)
  have hopt2grad : ‖dualGrad x0 h lamBar - dualGrad x0 h lamStar‖ ≤
      Real.sqrt (8 * (m : ℝ) * G ^ 2 * beps) := by
    refine Real.le_sqrt_of_sq_le (hgrad_sq.trans ?_)
    have hbeps_nn : 0 ≤ beps := by
      have hd_nn : 0 ≤ dualObj x0 h lamStar - dualObj x0 h lamBar :=
        sub_nonneg.2 (hmax hlamBar)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hdual_sub (by positivity : 0 ≤ (m : ℝ) * G ^ 2),
      show 0 ≤ (m : ℝ) * G ^ 2 * beps by positivity]
  have horacle := approx_oracle_bounds_of_lagrangian_sub_le x0 hh_cont hh_conv hlamBar_c hprim_sub
    hG.le hlip_bar
  have hgrad_close : ‖constraintVec h xBar - constraintVec h xStar‖ ≤
      Real.sqrt (16 * (m : ℝ) * G ^ 2 * beps) := by
    have htri : ‖constraintVec h xBar - constraintVec h xStar‖ ≤
        ‖constraintVec h xBar - dualGrad x0 h lamBar‖ +
          ‖dualGrad x0 h lamBar - dualGrad x0 h lamStar‖ := by
      rw [hgrad_star]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 : ‖constraintVec h xBar - dualGrad x0 h lamBar‖ ≤
        Real.sqrt ((m : ℝ) * G ^ 2 * beps) :=
      horacle.1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hteps_le (by positivity)))
    set A := Real.sqrt ((m : ℝ) * G ^ 2 * beps)
    have h8 : Real.sqrt (8 * (m : ℝ) * G ^ 2 * beps) = Real.sqrt 8 * A := by
      rw [show 8 * (m : ℝ) * G ^ 2 * beps = 8 * ((m : ℝ) * G ^ 2 * beps) by ring,
        Real.sqrt_mul (by norm_num)]
    have h16 : Real.sqrt (16 * (m : ℝ) * G ^ 2 * beps) = 4 * A := by
      have hs16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 16 * (m : ℝ) * G ^ 2 * beps = 16 * ((m : ℝ) * G ^ 2 * beps) by ring,
        Real.sqrt_mul (by norm_num), hs16]
    have hsqrt8_le : 1 + Real.sqrt 8 ≤ 4 := by
      have hs9 : Real.sqrt 8 ≤ 3 := by
        refine (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) ≤ 3 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      linarith
    rw [h16]
    calc ‖constraintVec h xBar - constraintVec h xStar‖
        ≤ A + Real.sqrt 8 * A := by linarith [htri, h1, hopt2grad, h8]
      _ = (1 + Real.sqrt 8) * A := by ring
      _ ≤ 4 * A := mul_le_mul_of_nonneg_right hsqrt8_le (Real.sqrt_nonneg _)
  have h16_simp : Real.sqrt (16 * (m : ℝ) * G ^ 2 * beps) =
      4 * Real.sqrt m * G * Real.sqrt beps := by
    have h1 : 16 * (m : ℝ) * G ^ 2 * beps = (4 * Real.sqrt m * G) ^ 2 * beps := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h4mRG : 4 * (m : ℝ) * R * G * Real.sqrt beps ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 4 * (m : ℝ) * R * G)).1 htol
  have hfeas : ∀ i, h i xBar ≤ ε := fun i ↦ by
    have hcoord : |h i xBar - h i xStar| ≤ ‖constraintVec h xBar - constraintVec h xStar‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (constraintVec h xBar - constraintVec h xStar) i
    have hsqrtm_le : Real.sqrt m ≤ (m : ℝ) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h4_le : 4 * Real.sqrt m * G * Real.sqrt beps ≤ 4 * (m : ℝ) * R * G * Real.sqrt beps := by
      have hbase : 4 * Real.sqrt m * G ≤ 4 * (m : ℝ) * R * G := by
        have hstep : 4 * Real.sqrt m * G ≤ 4 * (m : ℝ) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtm_le (by norm_num)) hG.le
        nlinarith [show 0 ≤ 4 * (m : ℝ) * G by positivity]
      exact mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg _)
    linarith [hxStar i, (le_abs_self _).trans (hcoord.trans
      ((hgrad_close.trans_eq h16_simp).trans (h4_le.trans h4mRG)))]
  have hkkt : -⟪lamBar, constraintVec h xBar⟫_ℝ ≤ 5 * ε := by
    have hcs_star : ⟪lamStar, constraintVec h xStar⟫_ℝ = 0 := by
      rw [inner_constraintVec_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦
        complementary_slackness_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar_c hstrong i
    have hdecomp : -⟪lamBar, constraintVec h xBar⟫_ℝ =
        -⟪lamBar, constraintVec h xBar - constraintVec h xStar⟫_ℝ +
          ⟪dualGrad x0 h lamStar, lamStar - lamBar⟫_ℝ - ⟪lamStar, constraintVec h xStar⟫_ℝ := by
      rw [hgrad_star, inner_sub_right, inner_sub_right,
        real_inner_comm (constraintVec h xStar) lamStar,
        real_inner_comm (constraintVec h xStar) lamBar]; ring
    have hlamBar_norm : ‖lamBar‖ ≤ Real.sqrt m * R := by
      refine (norm_le_sqrt_mul_linfNorm lamBar).trans (mul_le_mul_of_nonneg_left
        ((linfNorm_le_iff hR_pos.le).2 fun i ↦ ?_) (Real.sqrt_nonneg _))
      exact abs_le.2 ⟨by linarith [(hlamBar i).1], (hlamBar i).2⟩
    have ht1 : -⟪lamBar, constraintVec h xBar - constraintVec h xStar⟫_ℝ ≤ ε := by
      have hcs : -⟪lamBar, constraintVec h xBar - constraintVec h xStar⟫_ℝ ≤
          ‖lamBar‖ * ‖constraintVec h xBar - constraintVec h xStar‖ := by
        simpa [inner_neg_left, norm_neg] using
          real_inner_le_norm (-lamBar) (constraintVec h xBar - constraintVec h xStar)
      refine hcs.trans ((mul_le_mul hlamBar_norm (hgrad_close.trans_eq h16_simp)
        (norm_nonneg _) (by positivity)).trans ?_)
      have heq : (Real.sqrt m * R) * (4 * Real.sqrt m * G * Real.sqrt beps) =
          4 * (m : ℝ) * R * G * Real.sqrt beps := by
        rw [show (Real.sqrt m * R) * (4 * Real.sqrt m * G * Real.sqrt beps) =
          4 * (Real.sqrt m * Real.sqrt m) * R * G * Real.sqrt beps by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg m)]
      exact heq.trans_le h4mRG
    have ht2 : ⟪dualGrad x0 h lamStar, lamStar - lamBar⟫_ℝ ≤ 4 * ε := by
      have hconc_step := dualObj_le_add_inner_dualGrad x0 hh_cont hh_conv hlamStar_c hlamBar_c
      rw [show lamBar - lamStar = -(lamStar - lamBar) by abel, inner_neg_right] at hconc_step
      linarith
    linarith
  refine ⟨hopt2grad, hgrad_close, hkkt, ⟨fun x hx ↦ ?_, hfeas⟩⟩
  have hd_le := dualObj_le_lagrangian x0 hh_cont hh_conv hlamBar_c x
  have hlam_hx : ⟪lamBar, constraintVec h x⟫_ℝ ≤ 0 := by
    rw [inner_constraintVec_eq_sum]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlamBar i).1 (hx i)
  simp only [lagrangian_def] at hprim_sub hd_le; linarith

/-! ### 2. Fast Projection Method and Unconditional All-$\varepsilon > 0$ Guarantees -/

/-- Dual target accuracy $\bar{\varepsilon} = (\varepsilon / (4 m R G))^2$. -/
def paperDualTol (m : ℕ) (R G ε : ℝ) : ℝ := (ε / (4 * (m : ℝ) * R * G)) ^ 2

/-- Definitional unfolding of `paperDualTol`. -/
theorem paperDualTol_def (m : ℕ) (R G ε : ℝ) :
    paperDualTol m R G ε = (ε / (4 * (m : ℝ) * R * G)) ^ 2 := by rfl

/-- Internal Nesterov target accuracy $\tilde{\varepsilon} = \varepsilon^4 / (256 (m R G)^6)$. -/
def paperInternalTol (m : ℕ) (R G ε : ℝ) : ℝ := ε ^ 4 / (256 * ((m : ℝ) * R * G) ^ 6)

/-- Definitional unfolding of `paperInternalTol`. -/
theorem paperInternalTol_def (m : ℕ) (R G ε : ℝ) :
    paperInternalTol m R G ε = ε ^ 4 / (256 * ((m : ℝ) * R * G) ^ 6) := by rfl

/-- Algebraic relation $\tilde{\varepsilon} = (\bar{\varepsilon} / (m R G))^2$. -/
theorem paperInternalTol_eq_sq_paperDualTol (m : ℕ) (R G ε : ℝ) :
    paperInternalTol m R G ε = (paperDualTol m R G ε / ((m : ℝ) * R * G)) ^ 2 := by
  rw [paperInternalTol_def, paperDualTol_def]; ring

private lemma paperTol_props_of_le_sq {m : ℕ} {R G ε : ℝ} (hm : 0 < m) (hR : 0 < R) (hG : 0 < G)
    (hε : 0 < ε) (hε2 : ε ≤ 4 * ((m : ℝ) * R * G) ^ 2) :
    let beps := paperDualTol m R G ε
    let teps := paperInternalTol m R G ε
    0 < beps ∧ beps ≤ ε ∧ Real.sqrt beps ≤ ε / (4 * (m : ℝ) * R * G) ∧
      0 < teps ∧ teps ≤ beps ∧
      Real.sqrt ((m : ℝ) * G ^ 2 * teps) ≤ beps / (R * Real.sqrt m) := by
  intro beps teps
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set M := (m : ℝ) * R * G
  have hM_pos : 0 < M := by positivity
  have hbeps_eq : beps = (ε / (4 * M)) ^ 2 := by
    dsimp only [beps, M]; rw [paperDualTol_def]; ring
  have hbeps_pos : 0 < beps := by rw [hbeps_eq]; positivity
  have hbeps_le_M2 : beps ≤ M ^ 2 := by
    rw [hbeps_eq]
    exact (sq_le_sq₀ (by positivity) hM_pos.le).2 ((div_le_iff₀ (by positivity)).2 (by linarith))
  have hbeps_le_eps : beps ≤ ε := by
    rw [hbeps_eq, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hε2 hε.le, mul_nonneg hε.le (sq_nonneg M)]
  have htol : Real.sqrt beps ≤ ε / (4 * (m : ℝ) * R * G) := by
    rw [hbeps_eq, Real.sqrt_sq (by positivity)]; exact le_of_eq (by dsimp only [M]; ring)
  have hteps_eq : teps = (beps / M) ^ 2 := paperInternalTol_eq_sq_paperDualTol m R G ε
  have hteps_pos : 0 < teps := by rw [hteps_eq]; positivity
  have hteps_le_beps : teps ≤ beps := by
    rw [hteps_eq, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hbeps_le_M2 hbeps_pos.le]
  have hteps_grad : Real.sqrt ((m : ℝ) * G ^ 2 * teps) ≤ beps / (R * Real.sqrt m) := by
    rw [hteps_eq]
    have hinside : (m : ℝ) * G ^ 2 * (beps / M) ^ 2 = (beps / (R * Real.sqrt m)) ^ 2 := by
      dsimp only [M]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
      have hR_ne : R ≠ 0 := hR.ne'
      have hG_ne : G ≠ 0 := hG.ne'
      field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [hinside, Real.sqrt_sq (by positivity)]
  exact ⟨hbeps_pos, hbeps_le_eps, htol, hteps_pos, hteps_le_beps, hteps_grad⟩

/-- **Fast Projection Method**: composes `primalDualOracleNesterov` (`T_int` AGD steps) and a
cutting-plane trajectory constructor `mkSeq` over `dualBox m R` (`T_outer` outer steps). -/
def fastProjectionMethod {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R L : ℝ) (T_int T_outer : ℕ)
    (mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let oracle := fun lam ↦ primalDualOracleNesterov x0 h gradH L lam T_int
  let lamBar := cuttingPlaneOutput (dualBox m R) (fun lam ↦ (oracle lam).2.2) T_outer
    (mkSeq fun lam ↦ (oracle lam).2.1)
  ((oracle lamBar).1, lamBar)

/-- Definitional unfolding of `fastProjectionMethod`. -/
theorem fastProjectionMethod_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R L : ℝ) (T_int T_outer : ℕ)
    (mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m) :
    fastProjectionMethod x0 h gradH R L T_int T_outer mkSeq =
      let oracle := fun lam ↦ primalDualOracleNesterov x0 h gradH L lam T_int
      let lamBar := cuttingPlaneOutput (dualBox m R) (fun lam ↦ (oracle lam).2.2) T_outer
        (mkSeq fun lam ↦ (oracle lam).2.1)
      ((oracle lamBar).1, lamBar) := by rfl

private lemma cuttingPlaneOutput_mem_of_zero_mem {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Ov : EuclideanSpace ℝ (Fin m) → ℝ} (T : ℕ) {seq : CuttingPlaneSeq m}
    (h0 : seq.lam 0 ∈ D) : cuttingPlaneOutput D Ov T seq ∈ D := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h0
  · rcases (isCuttingPlaneOutput_cuttingPlaneOutput (Ov := Ov) hT h0).1 with ⟨_, _, hmem, heq⟩
    rwa [heq]

private lemma dualObj_sub_le_four_mul_of_gt_R {n m : ℕ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lamStar lamBar : EuclideanSpace ℝ (Fin m)}
    {R H G beps : ℝ} (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hm : 0 < m) (hH : 0 < H) (hG : 0 < G) (hbeps_pos : 0 < beps)
    (hgt : R < dualSolRadius m H G beps) (hxStar : xStar ∈ constraintSet h)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hlamBar : lamBar ∈ dualBox m R)
    (hlip_box : ∀ lam1 ∈ dualBox m R, ∀ lam2 ∈ dualBox m R, ∀ i,
      |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
        G * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖) :
    dualObj x0 h lamStar - dualObj x0 h lamBar ≤ 4 * beps := by
  set r := dualSolRadius m H G beps
  have hr_pos : 0 < r := dualSolRadius_pos hm hH hG hbeps_pos
  have hdist : ∀ i, |lamBar i - lamStar i| ≤ r := fun i ↦ by
    have hb := hlamBar i; have hs := hlamStar i
    exact (abs_le.2 ⟨by linarith [hb.1, hs.2], by linarith [hb.2, hs.1]⟩).trans hgt.le
  have hsub := dualObj_sub_le_of_lipschitz x0 hh_conv hxStar
    (dualBox_subset_dualCone m R hlamStar) hstrong hH_bound (dualBox_subset_dualCone m R hlamBar)
    (fun t ht ↦ norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv
      (dualBox_subset_dualCone m R ((convex_dualBox m R).add_smul_sub_mem hlamStar hlamBar ht))
      (dualBox_subset_dualCone m R hlamStar) hG.le
      (hlip_box _ ((convex_dualBox m R).add_smul_sub_mem hlamStar hlamBar ht) _ hlamStar))
    hr_pos.le hdist
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hG_ne : G ≠ 0 := hG.ne'; have hH_ne : H ≠ 0 := hH.ne'
  have hmrG : (m : ℝ) * G * r ≤ Real.sqrt beps / 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (min_le_right (beps / H) (Real.sqrt beps / G))
      (by positivity : 0 ≤ (m : ℝ) * G * (1 / (2 * m)))
    refine (by dsimp only [r]; rw [dualSolRadius_def]; linarith :
      (m : ℝ) * G * r ≤ (m : ℝ) * G * (1 / (2 * m)) * (Real.sqrt beps / G)).trans_eq
        (by field_simp)
  have hterm1 : (m : ℝ) ^ 2 * G ^ 2 * r ^ 2 ≤ beps / 4 :=
    (by ring : (m : ℝ) ^ 2 * G ^ 2 * r ^ 2 = ((m : ℝ) * G * r) ^ 2).trans_le
      (((sq_le_sq₀ (by positivity) (by positivity)).2 hmrG).trans_eq
        (by rw [div_pow, Real.sq_sqrt hbeps_pos.le]; norm_num))
  have hterm2 : (m : ℝ) * H * r ≤ beps / 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left (beps / H) (Real.sqrt beps / G))
      (by positivity : 0 ≤ (m : ℝ) * H * (1 / (2 * m)))
    refine (by dsimp only [r]; rw [dualSolRadius_def]; linarith :
      (m : ℝ) * H * r ≤ (m : ℝ) * H * (1 / (2 * m)) * (beps / H)).trans_eq (by field_simp)
  linarith

private lemma fastProjection_small_eps_core {n m T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G L B ε : ℝ}
    {mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hm : 0 < m) (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε2 : ε ≤ 4 * ((m : ℝ) * R * G) ^ 2)
    (hxStar : xStar ∈ constraintSet h) (hxStar_B : ‖xStar - x0‖ ≤ B)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hlip_box : ∀ lam1 ∈ dualBox m R, ∀ lam2 ∈ dualBox m R, ∀ i,
      |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
        G * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖)
    (hlip_oracle : ∀ lam ∈ dualBox m R, ∀ i,
      |h i (primalDualOracleNesterov x0 h gradH L lam T_int).1 - h i (primalMinimizer x0 h lam)| ≤
        G * ‖(primalDualOracleNesterov x0 h gradH L lam T_int).1 - primalMinimizer x0 h lam‖)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (h0_mem :
      (mkSeq fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1).lam 0 ∈ dualBox m R)
    (hcp :
      let beps := paperDualTol m R G ε
      let teps := paperInternalTol m R G ε
      let Og := fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1
      let Ov := fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.2
      dualSolRadius m H G beps ≤ R →
      IsApproxGradOracle (dualBox m R) (dualGrad x0 h) Og (Real.sqrt ((m : ℝ) * G ^ 2 * teps)) →
      IsApproxValOracle (dualBox m R) (dualObj x0 h) Ov teps →
      (∃ c ∈ dualBox m R, linfBall c (dualSolRadius m H G beps / 2) ⊆
        epsOptSet (dualBox m R) (dualObj x0 h) lamStar beps) →
      dualObj x0 h lamStar -
        dualObj x0 h (cuttingPlaneOutput (dualBox m R) Ov T_outer (mkSeq Og)) ≤ 4 * beps) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer mkSeq
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  intro out
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ (hh_smooth i).continuous
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar
  have hprim_star :=
    primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar_c hstrong
  have hmax_box : IsMaxOn (dualObj x0 h) (dualBox m R) lamStar := fun lam hlam ↦ by
    change dualObj x0 h lam ≤ dualObj x0 h lamStar; rw [hstrong]
    exact dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hh_cont hh_conv hxStar
      (dualBox_subset_dualCone m R hlam)
  obtain ⟨hbeps_pos, hbeps_le_eps, htol, hteps_pos, hteps_le_beps, hteps_grad⟩ :=
    paperTol_props_of_le_sq hm hR_pos hG hε hε2
  set beps := paperDualTol m R G ε
  set teps := paperInternalTol m R G ε
  set oracle := fun lam ↦ primalDualOracleNesterov x0 h gradH L lam T_int
  have horacle_spec : ∀ lam ∈ dualBox m R,
      ‖(oracle lam).2.1 - dualGrad x0 h lam‖ ≤ Real.sqrt ((m : ℝ) * G ^ 2 * teps) ∧
      |(oracle lam).2.2 - dualObj x0 h lam| ≤ teps ∧
      lagrangian x0 h (oracle lam).1 lam - dualObj x0 h lam ≤ teps := fun lam hlam ↦ by
    have hprim_lip := norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv
      (dualBox_subset_dualCone m R hlam) hlamStar_c hG.le (hlip_box lam hlam lamStar hlamStar)
    have hguar := primalDualOracleNesterov_guarantees x0 hh_conv hh_smooth hL hR_pos.le hB hG.le
      hteps_pos hlamStar hlam hprim_star hxStar_B hprim_lip (hlip_oracle lam hlam) hT_int
    exact ⟨hguar.1, hguar.2.2.2, primalDualOracleNesterov_lagrangian_sub_le x0 hh_conv hh_smooth
      hL hR_pos.le hB hG.le hteps_pos hlamStar hlam hprim_star hxStar_B hprim_lip hT_int⟩
  have hlamBar : out.2 ∈ dualBox m R := cuttingPlaneOutput_mem_of_zero_mem T_outer h0_mem
  have hdual_sub : dualObj x0 h lamStar - dualObj x0 h out.2 ≤ 4 * beps := by
    by_cases hrR : dualSolRadius m H G beps ≤ R
    · have hball := exists_linfBall_epsOpt_dualBox_of_nonneg x0 hh_conv hm hH hG hbeps_pos.le hrR
        hlamStar hxStar hstrong hH_bound fun lam1 h1 lam2 h2 ↦ norm_dualGrad_sub_le_of_lipschitz
          x0 hh_cont hh_conv (dualBox_subset_dualCone m R h1) (dualBox_subset_dualCone m R h2)
          hG.le (hlip_box lam1 h1 lam2 h2)
      exact hcp hrR (fun lam hlam ↦ by rw [norm_sub_rev]; exact (horacle_spec lam hlam).1)
        (fun lam hlam ↦ by rw [abs_sub_comm]; exact (horacle_spec lam hlam).2.1) hball
    · exact dualObj_sub_le_four_mul_of_gt_R hh_cont hh_conv hm hH hG hbeps_pos (lt_of_not_ge hrR)
        hxStar hH_bound hlamStar hstrong hlamBar hlip_box
  have hlip_s : ∀ i, |h i (primalMinimizer x0 h out.2) - h i xStar| ≤
      G * ‖primalMinimizer x0 h out.2 - xStar‖ := fun i ↦ by
    rw [← hprim_star]; exact hlip_box out.2 hlamBar lamStar hlamStar i
  exact ⟨hlamBar, (approxProjection_of_dual_suboptimality hh_conv hm hR hG hteps_le_beps
    hbeps_le_eps htol hxStar hlamStar hmax_box hstrong hlamBar hdual_sub
    (horacle_spec out.2 hlamBar).2.2 hlip_s (hlip_oracle out.2 hlamBar)).2.2.2⟩

private lemma approxProjection_of_large_eps {n m : ℕ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar lamBar : EuclideanSpace ℝ (Fin m)} {R G L ε : ℝ} (T_int : ℕ)
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 0 < m) (hR : 1 ≤ R) (hG : 0 < G) (hL : 0 ≤ L)
    (hε_large : 4 * ((m : ℝ) * R * G) ^ 2 < ε)
    (hxStar : xStar ∈ constraintSet h) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hlamBar : lamBar ∈ dualBox m R) :
    IsApproxProjection x0 h (6 * ε) ε
      (primalDualOracleNesterov x0 h gradH L lamBar T_int).1 := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ (hh_smooth i).continuous
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  set M := (m : ℝ) * R * G
  have hM_pos : 0 < M := by positivity
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar
  have hlamBar_c := dualBox_subset_dualCone m R hlamBar
  have hgrad_le : ∀ i, ‖gradH i xStar‖ ≤ G := fun i ↦ by
    set u := gradH i xStar
    have h1 := (strongConvexOn_univ_iff_first_order (fun x ↦ (hh_smooth i).hasFDerivAt x)).1
      (strongConvexOn_zero.2 (hh_conv i)) xStar (xStar + u)
    rw [add_sub_cancel_left, show gradH i xStar = u from rfl, real_inner_self_eq_norm_sq,
      zero_div, zero_mul, add_zero] at h1
    have h2 : h i (xStar + u) - h i xStar ≤ G * ‖u‖ := by
      have hl := (le_abs_self _).trans (hlip i (xStar + u) xStar)
      rwa [add_sub_cancel_left] at hl
    by_cases hu : ‖u‖ = 0
    · linarith
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      nlinarith
  have hkkt := kkt_stationarity_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar_c hstrong
    (fun i ↦ (hh_smooth i).hasFDerivAt xStar)
  have h2x_eq : (2 : ℝ) • (xStar - x0) = -∑ i, lamStar i • gradH i xStar :=
    eq_neg_of_add_eq_zero_left hkkt
  have hxStar_dist : ‖xStar - x0‖ ≤ M / 2 := by
    have hn1 : 2 * ‖xStar - x0‖ = ‖∑ i, lamStar i • gradH i xStar‖ := by
      have := congrArg norm h2x_eq
      rwa [norm_smul, Real.norm_ofNat, norm_neg] at this
    have hn2 : ‖∑ i, lamStar i • gradH i xStar‖ ≤ M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ R * G) fun i _ ↦ ?_).trans_eq
        ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hlamStar i).1]
        exact mul_le_mul (hlamStar i).2 (hgrad_le i) (norm_nonneg _) hR_pos.le
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [M]; ring
    linarith
  set xLam := primalMinimizer x0 h lamBar
  have hprim_star :=
    primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar_c hstrong
  have hlam_diff : ‖lamBar - lamStar‖ ≤ Real.sqrt m * R := by
    refine (norm_le_sqrt_mul_linfNorm _).trans (mul_le_mul_of_nonneg_left
      ((linfNorm_le_iff hR_pos.le).2 fun i ↦ ?_) (Real.sqrt_nonneg _))
    rw [PiLp.sub_apply]
    exact abs_le.2 ⟨by linarith [(hlamBar i).1, (hlamStar i).2],
      by linarith [(hlamBar i).2, (hlamStar i).1]⟩
  have hxLam_star : ‖xLam - xStar‖ ≤ M := by
    have hp := norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv hlamBar_c hlamStar_c
      hG.le (fun i ↦ hlip i _ _)
    rw [hprim_star] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left hlam_diff (by positivity)).trans_eq ?_)
    dsimp only [M]
    rw [show Real.sqrt m * G * (Real.sqrt m * R) = (Real.sqrt m * Real.sqrt m) * R * G by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg m)]
  have hx0_lam : ‖x0 - xLam‖ ≤ (3 / 2) * M := by
    have htri : ‖x0 - xLam‖ ≤ ‖x0 - xStar‖ + ‖xStar - xLam‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x0 - xStar) (xStar - xLam)
    rw [norm_sub_rev x0 xStar, norm_sub_rev xStar xLam] at htri
    linarith
  set xOut := (primalDualOracleNesterov x0 h gradH L lamBar T_int).1
  set β := 2 + (∑ i, lamBar i) * L
  have hsum_nn : 0 ≤ ∑ i, lamBar i := Finset.sum_nonneg fun i _ ↦ (hlamBar i).1
  have h2β : (2 : ℝ) ≤ β := by dsimp only [β]; linarith [mul_nonneg hsum_nn hL]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (β / 2) :=
    Real.one_le_sqrt.2 ((one_le_div zero_lt_two).2 h2β)
  have hinv_pos : 0 < 1 / Real.sqrt (β / 2) :=
    div_pos zero_lt_one (zero_lt_one.trans_le hsqrt_ge1)
  have hinv_le1 : 1 / Real.sqrt (β / 2) ≤ 1 :=
    div_le_one_of_le₀ hsqrt_ge1 (Real.sqrt_nonneg _)
  have hpow_le1 : (1 - 1 / Real.sqrt (β / 2)) ^ T_int ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have hsc := strongConvexOn_lagrangian x0 hh_conv hlamBar_c
  have hsm := hasLipschitzGrad_lagrangian x0 hh_smooth hlamBar_c
  have hmin_lam := primalMinimizer_isMinOn x0 hh_cont hh_conv hlamBar_c
  have hlyap := nesterovAGD_sub_le_lyapunov zero_lt_two hsc hsm xLam x0 T_int
  have hrhs_nn : 0 ≤ (lagrangian x0 h x0 lamBar - lagrangian x0 h xLam lamBar) +
      2 / 2 * ‖x0 - xLam‖ ^ 2 :=
    add_nonneg (sub_nonneg.2 (hmin_lam (mem_univ x0))) (by positivity)
  have hagd_le : lagrangian x0 h xOut lamBar - lagrangian x0 h xLam lamBar ≤
      (lagrangian x0 h x0 lamBar - lagrangian x0 h xLam lamBar) + ‖x0 - xLam‖ ^ 2 := by
    have h1 : (1 - 1 / Real.sqrt (β / 2)) ^ T_int *
        ((lagrangian x0 h x0 lamBar - lagrangian x0 h xLam lamBar) + 2 / 2 * ‖x0 - xLam‖ ^ 2) ≤
        1 * ((lagrangian x0 h x0 lamBar - lagrangian x0 h xLam lamBar) +
          2 / 2 * ‖x0 - xLam‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hpow_le1 hrhs_nn
    have hxOut_eq : xOut =
        nesterovAGD (fun x ↦ (2 : ℝ) • (x - x0) + ∑ i, lamBar i • gradH i x) 2 β x0 T_int := by
      dsimp only [xOut]; rw [primalDualOracleNesterov_def]
    rw [hxOut_eq]
    linarith
  have hcancel : (lagrangian x0 h x0 lamBar - lagrangian x0 h xLam lamBar) + ‖x0 - xLam‖ ^ 2 =
      ∑ i, lamBar i * (h i x0 - h i xLam) := by
    rw [lagrangian_eq_add_sum, lagrangian_eq_add_sum, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add, norm_sub_rev x0 xLam]
    have hsum_eq : ∑ i, lamBar i * h i x0 - ∑ i, lamBar i * h i xLam =
        ∑ i, lamBar i * (h i x0 - h i xLam) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsum_lip : ∑ i, lamBar i * (h i x0 - h i xLam) ≤ (3 / 2) * M ^ 2 := by
    have hs1 : ∑ i, lamBar i * (h i x0 - h i xLam) ≤ M * ‖x0 - xLam‖ := by
      refine (Finset.sum_le_sum (g := fun _ ↦ R * (G * ‖x0 - xLam‖)) fun i _ ↦ ?_).trans_eq ?_
      · have hhi : h i x0 - h i xLam ≤ G * ‖x0 - xLam‖ :=
          (le_abs_self _).trans (hlip i x0 xLam)
        exact (mul_le_mul_of_nonneg_left hhi (hlamBar i).1).trans
          (mul_le_mul_of_nonneg_right (hlamBar i).2 (by positivity))
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [M]; ring
    nlinarith
  have hxOut_lam_sq : ‖xOut - xLam‖ ^ 2 ≤ ((3 / 2) * M) ^ 2 := by
    have hq := norm_sub_primalMinimizer_sq_le x0 hh_cont hh_conv hlamBar_c xOut
    rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlamBar_c] at hq
    change ‖xOut - xLam‖ ^ 2 ≤ _ at hq
    linarith [sq_nonneg M]
  have hxOut_lam : ‖xOut - xLam‖ ≤ (3 / 2) * M :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hxOut_lam_sq
  rw [isApproxProjection_iff]
  refine ⟨fun x _ ↦ ?_, fun i ↦ ?_⟩
  · have htri : ‖xOut - x0‖ ≤ 3 * M := by
      have ht : ‖xOut - x0‖ ≤ ‖xOut - xLam‖ + ‖xLam - x0‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (xOut - xLam) (xLam - x0)
      rw [norm_sub_rev xLam x0] at ht
      linarith
    have hsq : ‖xOut - x0‖ ^ 2 ≤ (3 * M) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    have h9 : (3 * M) ^ 2 < 6 * ε := by
      have h9eq : (3 * M) ^ 2 = 9 * M ^ 2 := by ring
      linarith [sq_nonneg M]
    linarith [sq_nonneg ‖x - x0‖]
  · have htri : ‖xOut - xStar‖ ≤ (5 / 2) * M := by
      have ht : ‖xOut - xStar‖ ≤ ‖xOut - xLam‖ + ‖xLam - xStar‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (xOut - xLam) (xLam - xStar)
      linarith
    have hhi : h i xOut ≤ h i xStar + G * ‖xOut - xStar‖ := by
      linarith [(le_abs_self _).trans (hlip i xOut xStar)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmR : 1 ≤ (m : ℝ) * R := one_le_mul_of_one_le_of_one_le hm1 hR
    have hG_le_M : G ≤ M := by
      have := mul_le_mul_of_nonneg_right hmR hG.le
      rwa [one_mul] at this
    have hprod : G * ‖xOut - xStar‖ ≤ M * ((5 / 2) * M) :=
      mul_le_mul hG_le_M htri (norm_nonneg _) hM_pos.le
    have h52 : M * ((5 / 2) * M) < 4 * M ^ 2 := by
      have heq : M * ((5 / 2) * M) = (5 / 2) * M ^ 2 := by ring
      linarith [sq_pos_of_pos hM_pos]
    linarith [hxStar i]

/-- **Main Fast Projection Theorem** (Theorem 3.2): for arbitrary $\varepsilon > 0$ under convex
$L$-smooth globally $G$-Lipschitz constraints, `fastProjectionMethod` with the exact paper
tolerances `paperDualTol m R G ε` and `paperInternalTol m R G ε` outputs
`out.2 ∈ dualBox m R` and `IsApproxProjection x0 h (6 * ε) ε out.1`. -/
theorem fastProjection_isApproxProjection {n m T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R R0 H G L B ε θ : ℝ}
    {mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 0 < m) (hR : 1 ≤ R) (hR0 : R ≤ R0) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hxStar : xStar ∈ constraintSet h) (hxStar_B : ‖xStar - x0‖ ≤ B)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hexec : IsCuttingPlaneExec (dualBox m R)
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1) (boxSepOracle R) T_outer
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)))
    (hrate : HasCuttingPlaneRate θ
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M)
    (hM0_vol : MeasureTheory.volume
      ((mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M 0) ≤
        ENNReal.ofReal (R0 ^ m))
    (hT_outer : ((m : ℝ) / θ) *
      Real.log (R0 / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer mkSeq
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  intro out
  rcases le_or_gt ε (4 * ((m : ℝ) * R * G) ^ 2) with hε2 | hε_large
  · have hR_pos : 0 < R := zero_lt_one.trans_le hR
    obtain ⟨hbeps_pos, _, _, _, hteps_le_beps, hteps_grad⟩ :=
      paperTol_props_of_le_sq hm hR_pos hG hε hε2
    exact fastProjection_small_eps_core hh_conv hh_smooth hm hR hH hG hL hB hε hε2 hxStar
      hxStar_B hH_bound hlamStar hstrong (fun _ _ _ _ i ↦ hlip i _ _) (fun _ _ i ↦ hlip i _ _)
      hT_int hexec.1 fun _ hOg hOv ⟨c, _, hc_sub⟩ ↦
        (cuttingPlaneOutput_approx_convergence_of_vol hm hR_pos hR0
          (dualSolRadius_pos hm hH hG hbeps_pos) (dualBox_eq_linfBall_dualBoxCenter m R).le
          hM0_vol hc_sub (fun x hx y hy ↦ dualObj_le_add_inner_dualGrad x0
            (fun i ↦ (hh_smooth i).continuous) hh_conv
            (dualBox_subset_dualCone m R hx) (dualBox_subset_dualCone m R hy))
          hOg hteps_grad hOv hteps_le_beps (isSeparationOracle_boxSepOracle R) hexec hrate
          hT_outer).2
  · have hlamBar : out.2 ∈ dualBox m R := cuttingPlaneOutput_mem_of_zero_mem T_outer hexec.1
    exact ⟨hlamBar, approxProjection_of_large_eps T_int hh_conv hh_smooth hlip hm hR hG hL
      hε_large hxStar hlamStar hstrong hlamBar⟩

/-- Specialization of `fastProjection_isApproxProjection` with `R0 = R` (`volume (M_0) ≤ R^m`). -/
theorem fastProjection_isApproxProjection_dualBox {n m T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G L B ε θ : ℝ}
    {mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 0 < m) (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hxStar : xStar ∈ constraintSet h) (hxStar_B : ‖xStar - x0‖ ≤ B)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hexec : IsCuttingPlaneExec (dualBox m R)
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1) (boxSepOracle R) T_outer
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)))
    (hrate : HasCuttingPlaneRate θ
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M)
    (hM0_vol : MeasureTheory.volume
      ((mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M 0) ≤
        ENNReal.ofReal (R ^ m))
    (hT_outer : ((m : ℝ) / θ) *
      Real.log (R / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer mkSeq
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 :=
  fastProjection_isApproxProjection hh_conv hh_smooth hlip hm hR le_rfl hH hG hL hB hε hxStar
    hxStar_B hH_bound hlamStar hstrong hT_int hexec hrate hM0_vol hT_outer

/-- **Ellipsoid Fast Projection Theorem** ($m \ge 2$, concrete `ellipsoidSeq hm R`, valid for all
$\varepsilon > 0$ using `paperDualTol` and `paperInternalTol`). -/
theorem fastProjection_ellipsoid_isApproxProjection {n m T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G L B ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 2 ≤ m) (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hxStar : xStar ∈ constraintSet h) (hxStar_B : ‖xStar - x0‖ ≤ B)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hT_outer : 2 * (m : ℝ) * ((m : ℝ) + 1) *
      Real.log (Real.sqrt m * R / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer (ellipsoidSeq hm R)
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  intro out
  have hm_pos : 0 < m := by omega
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have h0_mem :
      (ellipsoidSeq hm R (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).lam 0 ∈
        dualBox m R :=
    (isCuttingPlaneExec_ellipsoidSeq hm hR_pos (T := 0)
      (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))).1
  rcases le_or_gt ε (4 * ((m : ℝ) * R * G) ^ 2) with hε2 | hε_large
  · obtain ⟨hbeps_pos, _, _, _, hteps_le_beps, hteps_grad⟩ :=
      paperTol_props_of_le_sq hm_pos hR_pos hG hε hε2
    exact fastProjection_small_eps_core hh_conv hh_smooth hm_pos hR hH hG hL hB hε hε2 hxStar
      hxStar_B hH_bound hlamStar hstrong (fun _ _ _ _ i ↦ hlip i _ _) (fun _ _ i ↦ hlip i _ _)
      hT_int h0_mem fun _ hOg hOv ⟨c, _, hc_sub⟩ ↦
        (ellipsoid_cuttingPlaneOutput_approx_convergence hm hR_pos
          (dualSolRadius_pos hm_pos hH hG hbeps_pos) hlamStar hc_sub
          (fun x hx y hy ↦ dualObj_le_add_inner_dualGrad x0
            (fun i ↦ (hh_smooth i).continuous) hh_conv
            (dualBox_subset_dualCone m R hx) (dualBox_subset_dualCone m R hy))
          hOg hteps_grad hOv hteps_le_beps hT_outer).2
  · have hlamBar : out.2 ∈ dualBox m R := cuttingPlaneOutput_mem_of_zero_mem T_outer h0_mem
    exact ⟨hlamBar, approxProjection_of_large_eps T_int hh_conv hh_smooth hlip hm_pos hR hG hL
      hε_large hxStar hlamStar hstrong hlamBar⟩

/-- Localized bounded-iterate Ellipsoid Fast Projection corollary ($m \ge 2$): when $G$-Lipschitz
continuity holds on the bounded primal minimizers and Nesterov iterates over `dualBox m R` (for
instance, smooth convex quadratic constraints) and $\varepsilon \le 4 (m R G)^2$,
`fastProjectionMethod` outputs an approximate projection without global Lipschitzness or
$r(\bar{\varepsilon}) \le R$. -/
theorem fastProjection_ellipsoid_isApproxProjection_local {n m T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G L B ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hm : 2 ≤ m) (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε2 : ε ≤ 4 * ((m : ℝ) * R * G) ^ 2)
    (hxStar : xStar ∈ constraintSet h) (hxStar_B : ‖xStar - x0‖ ≤ B)
    (hH_bound : ∀ i, |h i xStar| ≤ H) (hlamStar : lamStar ∈ dualBox m R)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hlip_box : ∀ lam1 ∈ dualBox m R, ∀ lam2 ∈ dualBox m R, ∀ i,
      |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
        G * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖)
    (hlip_oracle : ∀ lam ∈ dualBox m R, ∀ i,
      |h i (primalDualOracleNesterov x0 h gradH L lam T_int).1 - h i (primalMinimizer x0 h lam)| ≤
        G * ‖(primalDualOracleNesterov x0 h gradH L lam T_int).1 - primalMinimizer x0 h lam‖)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hT_outer : 2 * (m : ℝ) * ((m : ℝ) + 1) *
      Real.log (Real.sqrt m * R / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer (ellipsoidSeq hm R)
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  have hm_pos : 0 < m := by omega
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hbeps_pos, _, _, _, hteps_le_beps, hteps_grad⟩ :=
    paperTol_props_of_le_sq hm_pos hR_pos hG hε hε2
  exact fastProjection_small_eps_core hh_conv hh_smooth hm_pos hR hH hG hL hB hε hε2 hxStar
    hxStar_B hH_bound hlamStar hstrong hlip_box hlip_oracle hT_int
    ((isCuttingPlaneExec_ellipsoidSeq hm hR_pos (T := 0)
      (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))).1) fun _ hOg hOv ⟨c, _, hc_sub⟩ ↦
      (ellipsoid_cuttingPlaneOutput_approx_convergence hm hR_pos
        (dualSolRadius_pos hm_pos hH hG hbeps_pos) hlamStar hc_sub
        (fun x hx y hy ↦ dualObj_le_add_inner_dualGrad x0
          (fun i ↦ (hh_smooth i).continuous) hh_conv
          (dualBox_subset_dualCone m R hx) (dualBox_subset_dualCone m R hy))
        hOg hteps_grad hOv hteps_le_beps hT_outer).2

private lemma slater_dual_box_setup {n m : ℕ} {x0 : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {R H L B : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hB_bound : ∃ x ∈ constraintSet h, ‖x - x0‖ ≤ B)
    (hH_bound : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ H)
    (hR_dual : ∃ lamStar ∈ dualBox m R, IsMaxOn (dualObj x0 h) (dualCone m) lamStar) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)),
      xStar ∈ constraintSet h ∧ ‖xStar - x0‖ ≤ B ∧ (∀ i, |h i xStar| ≤ H) ∧
      lamStar ∈ dualBox m R ∧ dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ (hh_smooth i).continuous
  have hK_ne : (constraintSet h).Nonempty :=
    let ⟨xHat, hxHat⟩ := hSlater; ⟨xHat, fun i ↦ (hxHat i).le⟩
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, _⟩ :=
    existsUnique_primalProjection x0 hK_ne (isClosed_constraintSet hh_cont)
      (convex_constraintSet hh_conv)
  obtain ⟨xFeas, hxFeas_mem, hxFeas_B⟩ := hB_bound
  have hxStar_B : ‖xStar - x0‖ ≤ B :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hxStar_min hxFeas_mem)).trans hxFeas_B
  obtain ⟨lam0, hlam0_c, hlam0_max, hlam0_strong, _, _, _⟩ :=
    strong_duality_of_slater x0 hh_cont hh_conv hSlater hxStar_mem hxStar_min
  obtain ⟨lamStar, hlamStar_box, hlamStar_max⟩ := hR_dual
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar_box
  exact ⟨xStar, lamStar, hxStar_mem, hxStar_B, hH_bound xStar hxStar_mem, hlamStar_box,
    (le_antisymm (hlam0_max hlamStar_c) (hlamStar_max hlam0_c)).trans hlam0_strong⟩

/-- **Self-Contained Fast Projection Theorem under Standing Slater and Global $G$-Lipschitz
Assumptions** (Theorem 3.2): for arbitrary $\varepsilon > 0$, derives the primal projection $x^*$
and strong duality $d(\lambda^*) = \|x^* - x_0\|^2$ internally from Slater's condition,
$\min_{x \in \mathcal{K}} \|x - x_0\| \le B$, $\max_{x \in \mathcal{K}} |h_i(x)| \le H$, and
existence of a dual maximizer in `dualBox m R`, using the exact paper tolerances `paperDualTol` and
`paperInternalTol`. -/
theorem fastProjection_isApproxProjection_of_slater {n m T_int T_outer : ℕ}
    {x0 : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {R R0 H G L B ε θ : ℝ}
    {mkSeq : (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) → CuttingPlaneSeq m}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 0 < m) (hR : 1 ≤ R) (hR0 : R ≤ R0) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hB_bound : ∃ x ∈ constraintSet h, ‖x - x0‖ ≤ B)
    (hH_bound : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ H)
    (hR_dual : ∃ lamStar ∈ dualBox m R, IsMaxOn (dualObj x0 h) (dualCone m) lamStar)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hexec : IsCuttingPlaneExec (dualBox m R)
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1) (boxSepOracle R) T_outer
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)))
    (hrate : HasCuttingPlaneRate θ
      (mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M)
    (hM0_vol : MeasureTheory.volume
      ((mkSeq (fun lam ↦ (primalDualOracleNesterov x0 h gradH L lam T_int).2.1)).M 0) ≤
        ENNReal.ofReal (R0 ^ m))
    (hT_outer : ((m : ℝ) / θ) *
      Real.log (R0 / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer mkSeq
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  obtain ⟨xStar, lamStar, hxStar, hxStar_B, hH_s, hlamStar, hstrong⟩ :=
    slater_dual_box_setup hh_conv hh_smooth hSlater hB_bound hH_bound hR_dual
  exact fastProjection_isApproxProjection hh_conv hh_smooth hlip hm hR hR0 hH hG hL hB hε hxStar
    hxStar_B hH_s hlamStar hstrong hT_int hexec hrate hM0_vol hT_outer

/-- **Self-Contained Ellipsoid Fast Projection Theorem under Standing Slater and Global
$G$-Lipschitz Assumptions** ($m \ge 2$, valid for all $\varepsilon > 0$ using `paperDualTol` and
`paperInternalTol`). -/
theorem fastProjection_ellipsoid_isApproxProjection_of_slater {n m T_int T_outer : ℕ}
    {x0 : EuclideanSpace ℝ (Fin n)} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {R H G L B ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hm : 2 ≤ m) (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hB_bound : ∃ x ∈ constraintSet h, ‖x - x0‖ ≤ B)
    (hH_bound : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ H)
    (hR_dual : ∃ lamStar ∈ dualBox m R, IsMaxOn (dualObj x0 h) (dualCone m) lamStar)
    (hT_int : internalIterBound m R L B G (paperInternalTol m R G ε) ≤ T_int)
    (hT_outer : 2 * (m : ℝ) * ((m : ℝ) + 1) *
      Real.log (Real.sqrt m * R / dualSolRadius m H G (paperDualTol m R G ε)) < (T_outer : ℝ)) :
    let out := fastProjectionMethod x0 h gradH R L T_int T_outer (ellipsoidSeq hm R)
    out.2 ∈ dualBox m R ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  obtain ⟨xStar, lamStar, hxStar, hxStar_B, hH_s, hlamStar, hstrong⟩ :=
    slater_dual_box_setup hh_conv hh_smooth hSlater hB_bound hH_bound hR_dual
  exact fastProjection_ellipsoid_isApproxProjection hh_conv hh_smooth hlip hm hR hH hG hL hB hε
    hxStar hxStar_B hH_s hlamStar hstrong hT_int hT_outer

/-! ### 3. Single-Constraint Bisection Fast Projection and Arithmetic Complexity -/

/-- Scalar-to-`Fin 1` Euclidean multiplier lift `s ↦ [s]`. -/
def lamVec1D (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ s)

/-- Definitional unfolding of `lamVec1D`. -/
theorem lamVec1D_def (s : ℝ) : lamVec1D s = WithLp.toLp 2 (fun _ ↦ s) := by rfl

@[simp, grind =]
theorem lamVec1D_apply (s : ℝ) (i : Fin 1) : lamVec1D s i = s := by rfl

/-- **Single-Constraint Bisection Fast Projection**: composes `primalDualOracleNesterov` (`m = 1`)
with one-dimensional approximate concave bisection `bisect1DOutput` over `[0, R]` for arbitrary
$\varepsilon > 0$ using `paperDualTol 1 R G ε` and `paperInternalTol 1 R G ε`. -/
theorem singleConstraint_bisect_isApproxProjection {n T_int T_outer : ℕ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {h0 : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lamStar R H G L B ε : ℝ} (hh0_conv : ConvexOn ℝ Set.univ h0)
    (hh0_smooth : TauCeti.HasLipschitzGrad L h0 gradH0)
    (hlip : ∀ x y, |h0 x - h0 y| ≤ G * ‖x - y‖)
    (hR : 1 ≤ R) (hH : 0 < H) (hG : 0 < G) (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 < ε)
    (hxStar : h0 xStar ≤ 0) (hxStar_B : ‖xStar - x0‖ ≤ B) (hH_bound : |h0 xStar| ≤ H)
    (hlamStar : lamStar ∈ Set.Icc 0 R)
    (hstrong : dualObj x0 (fun _ : Fin 1 ↦ h0) (lamVec1D lamStar) = ‖xStar - x0‖ ^ 2)
    (hT_int : internalIterBound 1 R L B G (paperInternalTol 1 R G ε) ≤ T_int)
    (hT_outer : Nat.ceil (Real.log (R / (2 * dualSolRadius 1 H G (paperDualTol 1 R G ε))) /
      Real.log 2) + 1 ≤ T_outer) :
    let h : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ h0
    let oracle1D := fun s ↦ primalDualOracleNesterov x0 h (fun _ ↦ gradH0) L (lamVec1D s) T_int
    let lamBar := bisect1DOutput (fun s ↦ (oracle1D s).2.1 0) (fun s ↦ (oracle1D s).2.2) R T_outer
    lamBar ∈ Set.Icc 0 R ∧ IsApproxProjection x0 h (6 * ε) ε (oracle1D lamBar).1 := by
  intro h oracle1D lamBar
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hh_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (h i) := fun _ ↦ hh0_conv
  have hh_smooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad L (h i) gradH0 := fun _ ↦ hh0_smooth
  have hh_cont : ∀ i : Fin 1, Continuous (h i) := fun _ ↦ hh0_smooth.continuous
  have hxStar_mem : xStar ∈ constraintSet h := fun _ ↦ hxStar
  have hlamStar_box : lamVec1D lamStar ∈ dualBox 1 R := fun _ ↦ hlamStar
  have hlamStar_c := dualBox_subset_dualCone 1 R hlamStar_box
  have hlamBar_mem : lamBar ∈ Set.Icc 0 R := bisect1DOutput_mem_Icc _ _ hR_pos.le T_outer
  rcases le_or_gt ε (4 * ((1 : ℕ) * R * G) ^ 2) with hε2 | hε_large
  · have hprim_star :=
      primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar_mem hlamStar_c hstrong
    obtain ⟨hbeps_pos, hbeps_le_eps, htol, hteps_pos, hteps_le_beps, hteps_grad⟩ :=
      paperTol_props_of_le_sq Nat.one_pos hR_pos hG hε hε2
    set beps := paperDualTol 1 R G ε
    set teps := paperInternalTol 1 R G ε
    have hmax_box : IsMaxOn (dualObj x0 h) (dualBox 1 R) (lamVec1D lamStar) := fun lam hlam ↦ by
      change dualObj x0 h lam ≤ dualObj x0 h (lamVec1D lamStar); rw [hstrong]
      exact dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hh_cont hh_conv hxStar_mem
        (dualBox_subset_dualCone 1 R hlam)
    have horacle_spec : ∀ s ∈ Set.Icc 0 R,
        |(oracle1D s).2.1 0 - dualGrad x0 h (lamVec1D s) 0| ≤ Real.sqrt (1 * G ^ 2 * teps) ∧
        |(oracle1D s).2.2 - dualObj x0 h (lamVec1D s)| ≤ teps ∧
        lagrangian x0 h (oracle1D s).1 (lamVec1D s) - dualObj x0 h (lamVec1D s) ≤ teps :=
      fun s hs ↦ by
        have hs_box : lamVec1D s ∈ dualBox 1 R := fun _ ↦ hs
        have hprim_lip := norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv
          (dualBox_subset_dualCone 1 R hs_box) hlamStar_c hG.le (fun _ ↦ hlip _ _)
        have hguar := primalDualOracleNesterov_guarantees x0 hh_conv hh_smooth hL hR_pos.le hB
          hG.le hteps_pos hlamStar_box hs_box hprim_star hxStar_B hprim_lip (fun _ ↦ hlip _ _)
          hT_int
        have hcoord : |(oracle1D s).2.1 0 - dualGrad x0 h (lamVec1D s) 0| ≤
            ‖(oracle1D s).2.1 - dualGrad x0 h (lamVec1D s)‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le ((oracle1D s).2.1 - dualGrad x0 h (lamVec1D s)) 0
        exact ⟨by simpa using hcoord.trans hguar.1, hguar.2.2.2,
          primalDualOracleNesterov_lagrangian_sub_le x0 hh_conv hh_smooth hL hR_pos.le hB hG.le
            hteps_pos hlamStar_box hs_box hprim_star hxStar_B hprim_lip hT_int⟩
    have hconc1D : ∀ s ∈ Set.Icc 0 R, ∀ t ∈ Set.Icc 0 R,
        dualObj x0 h (lamVec1D t) ≤
          dualObj x0 h (lamVec1D s) + dualGrad x0 h (lamVec1D s) 0 * (t - s) :=
      fun s hs t ht ↦ by
        have hc := dualObj_le_add_inner_dualGrad x0 hh_cont hh_conv
          (dualBox_subset_dualCone 1 R (show lamVec1D s ∈ dualBox 1 R from fun _ ↦ hs))
          (dualBox_subset_dualCone 1 R (show lamVec1D t ∈ dualBox 1 R from fun _ ↦ ht))
        have hinn : ⟪dualGrad x0 h (lamVec1D s), lamVec1D t - lamVec1D s⟫_ℝ =
            dualGrad x0 h (lamVec1D s) 0 * (t - s) := by
          simp [PiLp.inner_apply, mul_comm]
        rwa [hinn] at hc
    have hεg1D : Real.sqrt (1 * G ^ 2 * teps) ≤ beps / R := by simpa using hteps_grad
    have hT_pos : 0 < T_outer := Nat.lt_of_lt_of_le (Nat.succ_pos _) hT_outer
    have hdual_sub :
        dualObj x0 h (lamVec1D lamStar) - dualObj x0 h (lamVec1D lamBar) ≤ 4 * beps := by
      rcases bisect1D_approx_convergence hR_pos hT_pos hconc1D
          (fun s hs ↦ (horacle_spec s hs).1) hεg1D (fun s hs ↦ (horacle_spec s hs).2.1)
          hteps_le_beps hlamStar (fun s hs ↦ hmax_box fun _ ↦ hs) with ⟨_, h4⟩ | ⟨_, hclose⟩
      · exact h4
      · set mid := bisect1DMid (fun s ↦ (oracle1D s).2.1 0) R (T_outer - 1)
        have hmid_mem : mid ∈ Set.Icc 0 R := bisect1DMid_mem_Icc _ hR_pos.le _
        set r := dualSolRadius 1 H G beps
        have hr_pos : 0 < r := dualSolRadius_pos Nat.one_pos hH hG hbeps_pos
        have hceil_le : Real.log (R / (2 * r)) / Real.log 2 ≤ (T_outer : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hT_outer)
        have hpow_ge : R / (2 * r) ≤ (2 : ℝ) ^ T_outer := by
          have hexp := Real.exp_le_exp.2 ((div_le_iff₀ (Real.log_pos (by norm_num))).1 hceil_le)
          rwa [Real.exp_log (by positivity), Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
        have hmid_dist : |mid - lamStar| ≤ 2 * r :=
          hclose.trans ((div_le_iff₀ (by positivity)).2
            (by linarith [(div_le_iff₀ (by positivity : 0 < 2 * r)).1 hpow_ge]))
        have hseg_lip : ∀ τ ∈ Icc (0 : ℝ) 1,
            ‖dualGrad x0 h (lamVec1D lamStar + τ • (lamVec1D mid - lamVec1D lamStar)) -
                dualGrad x0 h (lamVec1D lamStar)‖ ≤
              (((1 : ℕ) : ℝ) * G ^ 2) *
                ‖(lamVec1D lamStar + τ • (lamVec1D mid - lamVec1D lamStar)) -
                  lamVec1D lamStar‖ := by
          intro τ hτ
          set z := lamVec1D lamStar + τ • (lamVec1D mid - lamVec1D lamStar)
          have hz_box : z ∈ dualBox 1 R :=
            (convex_dualBox 1 R).add_smul_sub_mem hlamStar_box (fun _ ↦ hmid_mem) hτ
          exact norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv
            (dualBox_subset_dualCone 1 R hz_box) hlamStar_c hG.le fun _ ↦ hlip _ _
        have hgap_mid := dualObj_sub_le_of_lipschitz x0 hh_conv hxStar_mem hlamStar_c hstrong
          (fun _ ↦ hH_bound)
          (dualBox_subset_dualCone 1 R (show lamVec1D mid ∈ dualBox 1 R from fun _ ↦ hmid_mem))
          hseg_lip (by positivity : 0 ≤ 2 * r) fun i ↦ by
            rw [Subsingleton.elim i 0]; exact hmid_dist
        rw [Nat.cast_one, one_pow, one_mul, one_mul] at hgap_mid
        have h2r_eq : 2 * r = min (beps / H) (Real.sqrt beps / G) := by
          dsimp only [r]; rw [dualSolRadius_def]; push_cast; ring
        have hq1 : G ^ 2 * (2 * r) ^ 2 ≤ beps := by
          have hle : 2 * r ≤ Real.sqrt beps / G := h2r_eq.trans_le (min_le_right _ _)
          calc G ^ 2 * (2 * r) ^ 2
              ≤ G ^ 2 * (Real.sqrt beps / G) ^ 2 :=
                mul_le_mul_of_nonneg_left (sq_le_sq₀ (by positivity) (by positivity) |>.2 hle)
                  (sq_nonneg G)
            _ = beps := by
                have hG_ne : G ≠ 0 := hG.ne'
                field_simp; exact Real.sq_sqrt hbeps_pos.le
        have hq2 : H * (2 * r) ≤ beps :=
          (mul_le_mul_of_nonneg_left (h2r_eq.trans_le (min_le_left _ _)) hH.le).trans_eq
            (mul_div_cancel₀ _ hH.ne')
        have hmid_sub :
            dualObj x0 h (lamVec1D lamStar) - dualObj x0 h (lamVec1D mid) ≤ 2 * beps := by linarith
        have hov_le := le_ov_bisect1DOutput (fun s ↦ (oracle1D s).2.1 0)
          (fun s ↦ (oracle1D s).2.2) R (Nat.sub_lt hT_pos Nat.one_pos)
        linarith [(abs_le.1 (horacle_spec mid hmid_mem).2.1).1,
          (abs_le.1 (horacle_spec lamBar hlamBar_mem).2.1).2]
    exact ⟨hlamBar_mem, (approxProjection_of_dual_suboptimality hh_conv Nat.one_pos hR hG
      hteps_le_beps hbeps_le_eps htol hxStar_mem hlamStar_box hmax_box hstrong
      (fun _ ↦ hlamBar_mem) hdual_sub (horacle_spec lamBar hlamBar_mem).2.2 (fun _ ↦ hlip _ _)
      (fun _ ↦ hlip _ _)).2.2.2⟩
  · exact ⟨hlamBar_mem, approxProjection_of_large_eps T_int hh_conv hh_smooth
      (fun _ ↦ hlip) Nat.one_pos hR hG hL hε_large hxStar_mem hlamStar_box hstrong
      (fun _ ↦ hlamBar_mem)⟩

/-- Explicit outer cutting-plane iteration bound $\lfloor \max(0, \frac{m}{\theta}\log(R_0/r))
\rfloor + 1$. -/
def outerIterBound (m : ℕ) (θ R0 r : ℝ) : ℕ :=
  Nat.floor (max 0 (((m : ℝ) / θ) * Real.log (R0 / r))) + 1

/-- Definitional unfolding of `outerIterBound`. -/
theorem outerIterBound_def (m : ℕ) (θ R0 r : ℝ) :
    outerIterBound m θ R0 r = Nat.floor (max 0 (((m : ℝ) / θ) * Real.log (R0 / r))) + 1 := by rfl

/-- `outerIterBound m θ R0 r` strictly dominates `((m : ℝ) / θ) * log (R0 / r)`. -/
theorem lt_outerIterBound (m : ℕ) (θ R0 r : ℝ) :
    ((m : ℝ) / θ) * Real.log (R0 / r) < (outerIterBound m θ R0 r : ℝ) := by
  rw [outerIterBound_def, Nat.cast_add, Nat.cast_one]
  exact (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one _)

/-- Total inner Nesterov gradient-step calls `outerIterBound * internalIterBound`. -/
def totalGradCalls (m : ℕ) (θ R R0 L B G r teps : ℝ) : ℕ :=
  outerIterBound m θ R0 r * internalIterBound m R L B G teps

/-- Definitional unfolding of `totalGradCalls`. -/
theorem totalGradCalls_def (m : ℕ) (θ R R0 L B G r teps : ℝ) :
    totalGradCalls m θ R R0 L B G r teps =
      outerIterBound m θ R0 r * internalIterBound m R L B G teps := by rfl

/-- Total arithmetic work $n m \cdot T_{\mathrm{outer}} T_{\mathrm{int}} + \tau_{\mathrm{CP}}
T_{\mathrm{outer}}$. -/
def fastProjWork (n m τCP : ℕ) (θ R R0 L B G r teps : ℝ) : ℕ :=
  n * m * totalGradCalls m θ R R0 L B G r teps + τCP * outerIterBound m θ R0 r

/-- Definitional unfolding of `fastProjWork`. -/
theorem fastProjWork_def (n m τCP : ℕ) (θ R R0 L B G r teps : ℝ) :
    fastProjWork n m τCP θ R R0 L B G r teps =
      n * m * totalGradCalls m θ R R0 L B G r teps + τCP * outerIterBound m θ R0 r := by rfl

/-- Factored form `outerIterBound * (n * m * internalIterBound + τCP)` of `fastProjWork`. -/
theorem fastProjWork_factored (n m τCP : ℕ) (θ R R0 L B G r teps : ℝ) :
    fastProjWork n m τCP θ R R0 L B G r teps =
      outerIterBound m θ R0 r * (n * m * internalIterBound m R L B G teps + τCP) := by
  rw [fastProjWork_def, totalGradCalls_def]; ring

/-- Ellipsoid-instantiated arithmetic work ($\tau_{\mathrm{CP}} = m^2$, $\theta = \frac{1}{2(m+1)}$,
$R_0 = \sqrt{m} R$). -/
def ellipsoidFastProjWork (n m : ℕ) (R L B G r teps : ℝ) : ℕ :=
  fastProjWork n m (m ^ 2) (1 / (2 * ((m : ℝ) + 1))) R (Real.sqrt m * R) L B G r teps

/-- Definitional unfolding of `ellipsoidFastProjWork`. -/
theorem ellipsoidFastProjWork_def (n m : ℕ) (R L B G r teps : ℝ) :
    ellipsoidFastProjWork n m R L B G r teps =
      fastProjWork n m (m ^ 2) (1 / (2 * ((m : ℝ) + 1))) R (Real.sqrt m * R) L B G r teps := by rfl

/-- Vaidya-instantiated arithmetic work ($\tau_{\mathrm{CP}} = m^{2.5} = m^2 \sqrt{m}$,
$R_0 = R$). -/
def vaidyaFastProjWork (n m : ℕ) (θ R L B G r teps : ℝ) : ℝ :=
  (n : ℝ) * (m : ℝ) * (totalGradCalls m θ R R L B G r teps : ℝ) +
    (m : ℝ) ^ 2 * Real.sqrt m * (outerIterBound m θ R r : ℝ)

/-- Definitional unfolding of `vaidyaFastProjWork`. -/
theorem vaidyaFastProjWork_def (n m : ℕ) (θ R L B G r teps : ℝ) :
    vaidyaFastProjWork n m θ R L B G r teps =
      (n : ℝ) * (m : ℝ) * (totalGradCalls m θ R R L B G r teps : ℝ) +
        (m : ℝ) ^ 2 * Real.sqrt m * (outerIterBound m θ R r : ℝ) := by rfl

/-! ### 4. Joint Intended-Domain Two-Dimensional Nonlinear Ellipsoid Witnesses -/

private lemma abs_sqrt_norm_sq_add_one_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt (‖y‖ ^ 2 + 1)| ≤ ‖x - y‖ := by
  set s := Real.sqrt (‖x‖ ^ 2 + 1)
  set t := Real.sqrt (‖y‖ ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hx_le_s : ‖x‖ ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hy_le_t : ‖y‖ ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have hprod : (s - t) * (s + t) = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by
    have hs2 : s ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs : |s - t| * (s + t) ≤ ‖x - y‖ * (s + t) := by
    have h1 := congrArg abs hprod
    rw [abs_mul, abs_mul, abs_of_pos (add_pos hs_pos ht_pos),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)] at h1
    calc |s - t| * (s + t) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := h1
      _ ≤ ‖x - y‖ * (s + t) :=
          mul_le_mul (abs_norm_sub_norm_le x y) (add_le_add hx_le_s hy_le_t) (by positivity)
            (norm_nonneg _)
  exact le_of_mul_le_mul_right habs (add_pos hs_pos ht_pos)

/-- **Joint Globally-$G$-Lipschitz All-$\varepsilon > 0$ Non-Vacuity Witness** on
`EuclideanSpace ℝ (Fin 2)` ($n = 2$, $m = 2$): projects $x_0 = (2, 0)$ onto two genuinely
nonlinear, smooth, convex, globally $1$-Lipschitz hyperbolic-surface constraints
$h_0(x) = \sqrt{\|x\|^2 + 1} - \sqrt{2} \le 0$ and
$h_1(x) = \sqrt{\|x\|^2 + 1} - \sqrt{10} \le 0$ ($\mathcal{K} = \overline{\mathbb{B}}(0, 1)$,
$x^* = (1, 0)$, Slater point $\hat{x} = 0$, $R = 3$, $H = 4$, $G = 1$, $L = 2$, $B = 1$),
instantiating `fastProjection_ellipsoid_isApproxProjection_of_slater` simultaneously for **every**
$\varepsilon > 0$ with `paperDualTol` and `paperInternalTol`. -/
theorem fastProjection_ellipsoid_slater_twoDim_witness :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2,
        fun x ↦ Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 10]
    let gradH : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (1 / Real.sqrt (‖x‖ ^ 2 + 1)) • x
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i)) ∧
    (∀ i x y, |h i x - h i y| ≤ 1 * ‖x - y‖) ∧
    (∃ xHat, ∀ i, h i xHat < 0) ∧
    x0 ∉ constraintSet h ∧
    (∃ x ∈ constraintSet h, ‖x - x0‖ ≤ 1) ∧
    (∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ 4) ∧
    (∃ lamStar ∈ dualBox 2 3, IsMaxOn (dualObj x0 h) (dualCone 2) lamStar) ∧
    ∀ {ε : ℝ}, 0 < ε →
      let beps := paperDualTol 2 3 1 ε
      let teps := paperInternalTol 2 3 1 ε
      let T_int := internalIterBound 2 3 2 1 1 teps
      let T_outer := outerIterBound 2 (1 / (2 * ((2 : ℝ) + 1))) (Real.sqrt 2 * 3)
        (dualSolRadius 2 4 1 beps)
      let out := fastProjectionMethod x0 h gradH 3 2 T_int T_outer (ellipsoidSeq (by decide) 3)
      out.2 ∈ dualBox 2 3 ∧ IsApproxProjection x0 h (6 * ε) ε out.1 := by
  intro x0 h gradH
  have hphi_fderiv : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun z ↦ Real.sqrt (‖z‖ ^ 2 + 1) - c)
        (innerSL ℝ ((1 / Real.sqrt (‖x‖ ^ 2 + 1)) • x)) x := fun c x ↦ by
    have hd1 := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul 2).add_const 1
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (‖z‖ ^ 2 / 2) + 1) =
        fun z ↦ ‖z‖ ^ 2 + 1 := by ext z; ring
    rw [heq] at hd1
    have hs_ne : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
    have hds := (hd1.sqrt hs_ne).sub_const c
    refine hds.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, id_eq]
    have hsqrt_ne : Real.sqrt (‖x‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp [hsqrt_ne]
  have hgrad_lip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖(1 / Real.sqrt (‖x‖ ^ 2 + 1)) • x - (1 / Real.sqrt (‖y‖ ^ 2 + 1)) • y‖ ≤ 2 * ‖x - y‖ :=
    fun x y ↦ by
      set s := Real.sqrt (‖x‖ ^ 2 + 1)
      set t := Real.sqrt (‖y‖ ^ 2 + 1)
      have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖x‖])
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hy_le_t : ‖y‖ ≤ t := Real.le_sqrt_of_sq_le (by linarith)
      have hsplit : (1 / s) • x - (1 / t) • y =
          (1 / s) • (x - y) + (1 / s - 1 / t) • y := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsplit]
      have h1 : ‖(1 / s) • (x - y)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hs1 (Real.sqrt_nonneg _))
          (norm_nonneg _)).trans_eq (one_mul _)
      have h2 : ‖(1 / s - 1 / t) • y‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          show 1 / s - 1 / t = (t - s) / (s * t) by field_simp [(zero_lt_one.trans_le hs1).ne',
            ht_pos.ne'],
          abs_div, abs_of_pos (mul_pos (zero_lt_one.trans_le hs1) ht_pos), abs_sub_comm]
        have hst : |s - t| ≤ ‖x - y‖ := abs_sqrt_norm_sq_add_one_sub_le x y
        have hyt : ‖y‖ / (s * t) ≤ 1 := (div_le_one (mul_pos (zero_lt_one.trans_le hs1) ht_pos)).2
          (hy_le_t.trans (by nlinarith))
        calc |s - t| / (s * t) * ‖y‖ = |s - t| * (‖y‖ / (s * t)) := by ring
          _ ≤ ‖x - y‖ * 1 := mul_le_mul hst hyt (by positivity) (norm_nonneg _)
          _ = ‖x - y‖ := mul_one _
      linarith [norm_add_le ((1 / s) • (x - y)) ((1 / s - 1 / t) • y)]
  have hh_smooth : ∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i) := fun i ↦ by
    fin_cases i <;> exact TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_two, hphi_fderiv _, hgrad_lip⟩
  have hphi_conv : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖z‖ ^ 2 + 1)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    set s := Real.sqrt (‖x‖ ^ 2 + 1)
    set t := Real.sqrt (‖y‖ ^ 2 + 1)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hxy : ‖x‖ * ‖y‖ + 1 ≤ s * t := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have htri_sq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : 1 = (a + b) ^ 2 := by rw [hab]; norm_num
    calc ‖a • x + b • y‖ ^ 2 + 1
        ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 + (a + b) ^ 2 := by linarith
      _ = a ^ 2 * (‖x‖ ^ 2 + 1) + b ^ 2 * (‖y‖ ^ 2 + 1) + 2 * (a * b) * (‖x‖ * ‖y‖ + 1) := by ring
      _ = a ^ 2 * s ^ 2 + b ^ 2 * t ^ 2 + 2 * (a * b) * (‖x‖ * ‖y‖ + 1) := by rw [hs2, ht2]
      _ ≤ a ^ 2 * s ^ 2 + b ^ 2 * t ^ 2 + 2 * (a * b) * (s * t) := by
          linarith [mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 2 * (a * b))]
      _ = (a * s + b * t) ^ 2 := by ring
  have hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    fin_cases i <;> exact hphi_conv.sub (concaveOn_const _ convex_univ)
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ (hh_smooth i).continuous
  have hlip : ∀ i x y, |h i x - h i y| ≤ 1 * ‖x - y‖ := fun i x y ↦ by
    rw [one_mul]
    fin_cases i
    · change |(Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) -
          (Real.sqrt (‖y‖ ^ 2 + 1) - Real.sqrt 2)| ≤ ‖x - y‖
      rw [sub_sub_sub_cancel_right]
      exact abs_sqrt_norm_sq_add_one_sub_le x y
    · change |(Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 10) -
          (Real.sqrt (‖y‖ ^ 2 + 1) - Real.sqrt 10)| ≤ ‖x - y‖
      rw [sub_sub_sub_cancel_right]
      exact abs_sqrt_norm_sq_add_one_sub_le x y
  have hsqrt2_gt1 : 1 < Real.sqrt 2 :=
    (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hsqrt10_gt1 : 1 < Real.sqrt 10 :=
    (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hsqrt2_le_sqrt10 : Real.sqrt 2 ≤ Real.sqrt 10 := Real.sqrt_le_sqrt (by norm_num)
  have hsqrt10_le4 : Real.sqrt 10 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hSlater : ∃ xHat, ∀ i, h i xHat < 0 := ⟨0, fun i ↦ by
    fin_cases i <;> (dsimp [h]; simp [hsqrt2_gt1, hsqrt10_gt1])⟩
  have hx0_sq : ‖x0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [x0]; norm_num
  have hx0_not_mem : x0 ∉ constraintSet h := fun hx0_mem ↦ by
    have h0 := hx0_mem 0
    dsimp [h] at h0
    rw [hx0_sq, show (4 : ℝ) + 1 = 5 by norm_num] at h0
    have hgt : Real.sqrt 2 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxStar_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [xStar]; norm_num
  have hxStar_mem : xStar ∈ constraintSet h := fun i ↦ by
    fin_cases i
    · dsimp [h]; rw [hxStar_sq]; norm_num
    · dsimp [h]; rw [hxStar_sq, show (1 : ℝ) + 1 = 2 by norm_num]; linarith
  have hxStar_sub_sq : ‖xStar - x0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [xStar, x0]; norm_num
  have hB_bound : ∃ x ∈ constraintSet h, ‖x - x0‖ ≤ 1 :=
    ⟨xStar, hxStar_mem, by nlinarith [norm_nonneg (xStar - x0)]⟩
  have hH_bound : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ 4 := fun x hx i ↦ by
    have hge1 : 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖x‖])
    have hle_s2 : Real.sqrt (‖x‖ ^ 2 + 1) ≤ Real.sqrt 2 := by
      have hx0 := hx 0; dsimp [h] at hx0; linarith
    fin_cases i <;>
      (dsimp [h]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  set lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.sqrt 2, 0]
  have h2sqrt2_le3 : 2 * Real.sqrt 2 ≤ 3 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlamStar_box : lamStar ∈ dualBox 2 3 := fun i ↦ by
    fin_cases i <;> (dsimp [lamStar]; constructor <;> linarith [Real.sqrt_nonneg 2])
  have hR_dual : ∃ lamS ∈ dualBox 2 3, IsMaxOn (dualObj x0 h) (dualCone 2) lamS := by
    refine ⟨lamStar, hlamStar_box, ?_⟩
    have hlamStar_c := dualBox_subset_dualCone 2 3 hlamStar_box
    have hgrad_zero : (2 : ℝ) • (xStar - x0) + ∑ i, lamStar i • gradH i xStar = 0 := by
      rw [Fin.sum_univ_two]
      ext j
      have hs2_ne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans hsqrt2_gt1).ne'
      fin_cases j <;>
        (dsimp [lamStar, gradH, xStar, x0]
         rw [hxStar_sq, show (1 : ℝ) + 1 = 2 by norm_num]
         field_simp; ring)
    have hmin_lag : IsMinOn (fun z ↦ lagrangian x0 h z lamStar) Set.univ xStar := fun z _ ↦ by
      have hsc := (strongConvexOn_lagrangian x0 hh_conv hlamStar_c).mono zero_le_two
      have hfo := (strongConvexOn_univ_iff_first_order
        (fun y ↦ hasFDerivAt_lagrangian x0 lamStar (fun i ↦ (hh_smooth i).hasFDerivAt y))).1
        (strongConvexOn_zero.2 (strongConvexOn_zero.1 hsc)) xStar z
      rw [hgrad_zero, inner_zero_left] at hfo
      change lagrangian x0 h xStar lamStar ≤ lagrangian x0 h z lamStar
      linarith
    have hd_eq : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 := by
      rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlamStar_c,
        ← primalMinimizer_unique x0 hh_cont hh_conv hlamStar_c hmin_lag, lagrangian_eq_add_sum,
        Fin.sum_univ_two]
      dsimp [lamStar, h]; rw [hxStar_sq]; norm_num
    intro lam hlam
    change dualObj x0 h lam ≤ dualObj x0 h lamStar
    rw [hd_eq]
    exact dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hh_cont hh_conv hxStar_mem hlam
  refine ⟨hh_conv, hh_smooth, hlip, hSlater, hx0_not_mem, hB_bound, hH_bound, hR_dual,
    fun {ε} hε ↦ ?_⟩
  set beps := paperDualTol 2 3 1 ε
  set teps := paperInternalTol 2 3 1 ε
  have hT_outer_lt : 2 * (2 : ℝ) * ((2 : ℝ) + 1) *
      Real.log (Real.sqrt 2 * 3 / dualSolRadius 2 4 1 beps) <
      (outerIterBound 2 (1 / (2 * ((2 : ℝ) + 1))) (Real.sqrt 2 * 3)
        (dualSolRadius 2 4 1 beps) : ℝ) := by
    have hl := lt_outerIterBound 2 (1 / (2 * ((2 : ℝ) + 1))) (Real.sqrt 2 * 3)
      (dualSolRadius 2 4 1 beps)
    have heq : ((2 : ℕ) : ℝ) / (1 / (2 * ((2 : ℝ) + 1))) = 2 * (2 : ℝ) * ((2 : ℝ) + 1) := by
      norm_num
    rwa [heq] at hl
  exact fastProjection_ellipsoid_isApproxProjection_of_slater hh_conv hh_smooth hlip (by decide)
    (by norm_num) (by norm_num) zero_lt_one zero_le_two zero_le_one hε hSlater hB_bound hH_bound
    hR_dual le_rfl hT_outer_lt

/-- **Joint Quadratic Ellipsoid Non-Vacuity Witness** on `EuclideanSpace ℝ (Fin 2)` ($n = 2$,
$m = 2$): projects $x_0 = (2, 0)$ onto two nonlinear smooth convex quadratic constraints
$h_0(x) = \|x\|^2 - 1 \le 0$ and $h_1(x) = \|x\|^2 - 9 \le 0$ with $R = 2$, $H = 9$, $G = 6$,
$L = 2$, $B = 1$, and $\varepsilon = 1/2$, verifying **every** hypothesis of
`fastProjection_ellipsoid_isApproxProjection_local` and `IsCuttingPlaneExec` simultaneously on the
genuine rank-1 matrix-update Ellipsoid trajectory `ellipsoidSeq`. -/
theorem fastProjection_ellipsoid_twoDim_witness :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun x ↦ ‖x‖ ^ 2 - 1, fun x ↦ ‖x‖ ^ 2 - 9]
    let gradH : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (2 : ℝ) • x
    let beps : ℝ := paperDualTol 2 2 6 (1 / 2)
    let teps : ℝ := paperInternalTol 2 2 6 (1 / 2)
    let T_int : ℕ := internalIterBound 2 2 2 1 6 teps
    let T_outer : ℕ := outerIterBound 2 (1 / (2 * ((2 : ℝ) + 1))) (Real.sqrt 2 * 2)
      (dualSolRadius 2 9 6 beps)
    let out := fastProjectionMethod x0 h gradH 2 2 T_int T_outer (ellipsoidSeq (by decide) 2)
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i)) ∧
    xStar ∈ constraintSet h ∧ ‖xStar - x0‖ ≤ 1 ∧ (∀ i, |h i xStar| ≤ 9) ∧
    lamStar ∈ dualBox 2 2 ∧ dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 ∧
    dualSolRadius 2 9 6 beps ≤ 2 ∧
    IsCuttingPlaneExec (dualBox 2 2)
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH 2 lam T_int).2.1) (boxSepOracle 2) T_outer
      (ellipsoidSeq (by decide) 2
        (fun lam ↦ (primalDualOracleNesterov x0 h gradH 2 lam T_int).2.1)) ∧
    out.2 ∈ dualBox 2 2 ∧ IsApproxProjection x0 h (6 * (1 / 2)) (1 / 2) out.1 := by
  intro x0 xStar lamStar h gradH beps teps T_int T_outer out
  have hquad_fderiv : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun z ↦ ‖z‖ ^ 2 - c) (innerSL ℝ ((2 : ℝ) • x)) x := fun c x ↦ by
    have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul 2).sub_const c
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (‖z‖ ^ 2 / 2) - c) =
        fun z ↦ ‖z‖ ^ 2 - c := by ext z; ring
    rw [heq] at hd
    refine hd.congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hquad_smooth : ∀ c : ℝ, TauCeti.HasLipschitzGrad 2 (fun z ↦ ‖z‖ ^ 2 - c)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) := fun c ↦
    TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_two, hquad_fderiv c, fun x y ↦ by
      rw [← smul_sub, norm_smul, Real.norm_ofNat]⟩
  have hh_smooth : ∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i) := fun i ↦ by
    fin_cases i <;> exact hquad_smooth _
  have hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    have hc0 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := by
      simpa using strongConvexOn_zero.1 ((strongConvexOn_norm_sub_sq 0).mono zero_le_two)
    fin_cases i <;> exact hc0.sub (concaveOn_const _ convex_univ)
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ (hh_smooth i).continuous
  have hx0_sq : ‖x0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [x0]; norm_num
  have hx0_norm : ‖x0‖ = 2 := by nlinarith [norm_nonneg x0]
  have hxStar_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [xStar]; norm_num
  have hxStar_sub_sq : ‖xStar - x0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [xStar, x0]; norm_num
  have hxStar_B : ‖xStar - x0‖ ≤ 1 := by nlinarith [norm_nonneg (xStar - x0)]
  have hxStar_mem : xStar ∈ constraintSet h := fun i ↦ by
    fin_cases i <;> (dsimp [h]; rw [hxStar_sq]; norm_num)
  have hH_bound : ∀ i, |h i xStar| ≤ 9 := fun i ↦ by
    fin_cases i <;> (dsimp [h]; rw [hxStar_sq]; norm_num)
  have hlamStar_box : lamStar ∈ dualBox 2 2 := fun i ↦ by
    fin_cases i <;> (dsimp [lamStar]; norm_num)
  have hprim_eq : ∀ lam ∈ dualCone 2,
      primalMinimizer x0 h lam = (1 / (1 + lam 0 + lam 1)) • x0 := fun lam hlam ↦ by
    set s := lam 0 + lam 1
    have hs_pos : 0 < 1 + s := by linarith [hlam 0, hlam 1]
    rw [show 1 + lam 0 + lam 1 = 1 + s by ring]
    refine (primalMinimizer_unique x0 hh_cont hh_conv hlam (x := (1 / (1 + s)) • x0)
      fun x _ ↦ ?_).symm
    change lagrangian x0 h ((1 / (1 + s)) • x0) lam ≤ lagrangian x0 h x lam
    have hlag_form : ∀ z : EuclideanSpace ℝ (Fin 2),
        lagrangian x0 h z lam = ‖z - x0‖ ^ 2 + s * ‖z‖ ^ 2 - lam 0 - 9 * lam 1 := fun z ↦ by
      rw [lagrangian_eq_add_sum, Fin.sum_univ_two]
      dsimp only [h, s, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hlag_form, hlag_form]
    have hdiff : (‖x - x0‖ ^ 2 + s * ‖x‖ ^ 2) -
        (‖(1 / (1 + s)) • x0 - x0‖ ^ 2 + s * ‖(1 / (1 + s)) • x0‖ ^ 2) =
        (1 + s) * ‖x - (1 / (1 + s)) • x0‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      have hs_ne : 1 + s ≠ 0 := hs_pos.ne'
      field_simp; ring
    nlinarith [sq_nonneg ‖x - (1 / (1 + s)) • x0‖]
  have hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 := by
    have hlamStar_c := dualBox_subset_dualCone 2 2 hlamStar_box
    rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlamStar_c,
      hprim_eq lamStar hlamStar_c, lagrangian_eq_add_sum, Fin.sum_univ_two]
    have hhalf : (1 / (1 + lamStar 0 + lamStar 1)) • x0 = xStar := by
      ext i; fin_cases i <;> (dsimp [lamStar, x0, xStar]; norm_num)
    rw [hhalf, hxStar_sub_sq]; dsimp [lamStar, h]; rw [hxStar_sq]; norm_num
  have hlip_ball3 : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 3 → ‖v‖ ≤ 3 → ∀ i,
      |h i u - h i v| ≤ 6 * ‖u - v‖ := fun u v hu hv i ↦ by
    have hhi : h i u - h i v = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by fin_cases i <;> (dsimp [h]; ring)
    rw [hhi, show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact (mul_le_mul (by linarith : ‖u‖ + ‖v‖ ≤ 6) (abs_norm_sub_norm_le u v) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  have hprim_norm_le2 : ∀ lam ∈ dualBox 2 2, ‖primalMinimizer x0 h lam‖ ≤ 2 := fun lam hlam ↦ by
    rw [hprim_eq lam (dualBox_subset_dualCone 2 2 hlam), norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.2 (by linarith [(hlam 0).1, (hlam 1).1])), hx0_norm,
      one_div_mul_eq_div]
    exact (div_le_iff₀ (by linarith [(hlam 0).1, (hlam 1).1])).2
      (by linarith [(hlam 0).1, (hlam 1).1])
  have hlip_box : ∀ lam1 ∈ dualBox 2 2, ∀ lam2 ∈ dualBox 2 2, ∀ i,
      |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
        6 * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ :=
    fun lam1 h1 lam2 h2 ↦ hlip_ball3 _ _ ((hprim_norm_le2 lam1 h1).trans (by norm_num))
      ((hprim_norm_le2 lam2 h2).trans (by norm_num))
  have hε2 : (1 / 2 : ℝ) ≤ 4 * ((2 : ℝ) * 2 * 6) ^ 2 := by norm_num
  have hteps_pos : 0 < teps := by dsimp [teps]; rw [paperInternalTol_def]; norm_num
  have hteps_le_qtr : teps ≤ 1 / 4 := by dsimp [teps]; rw [paperInternalTol_def]; norm_num
  have hrR : dualSolRadius 2 9 6 beps ≤ 2 := by
    have hbeps_le : beps ≤ 1 := by dsimp [beps]; rw [paperDualTol_def]; norm_num
    rw [dualSolRadius_def]
    calc (1 / (2 * (2 : ℝ))) * min (beps / 9) (Real.sqrt beps / 6)
        ≤ (1 / 4) * (beps / 9) := by
          have := min_le_left (beps / 9) (Real.sqrt beps / 6); linarith
      _ ≤ 2 := by linarith
  have hprim_star : primalMinimizer x0 h lamStar = xStar :=
    primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar_mem
      (dualBox_subset_dualCone 2 2 hlamStar_box) hstrong
  have hxLam_norm : ∀ lam ∈ dualBox 2 2,
      ‖(primalDualOracleNesterov x0 h gradH 2 lam T_int).1‖ ≤ 5 / 2 := fun lam hlam ↦ by
    have hprim_lip := norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv
      (dualBox_subset_dualCone 2 2 hlam) (dualBox_subset_dualCone 2 2 hlamStar_box) (by norm_num)
      (hlip_box lam hlam lamStar hlamStar_box)
    have hsub := primalDualOracleNesterov_lagrangian_sub_le x0 hh_conv hh_smooth zero_le_two
      zero_le_two zero_le_one (by norm_num) hteps_pos hlamStar_box hlam hprim_star hxStar_B
      hprim_lip (le_rfl : internalIterBound 2 2 2 1 6 teps ≤ T_int)
    have hsq := (norm_sub_primalMinimizer_sq_le x0 hh_cont hh_conv
      (dualBox_subset_dualCone 2 2 hlam) _).trans (hsub.trans hteps_le_qtr)
    have hdist : ‖(primalDualOracleNesterov x0 h gradH 2 lam T_int).1 -
        primalMinimizer x0 h lam‖ ≤ 1 / 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith)
    linarith [norm_sub_norm_le (primalDualOracleNesterov x0 h gradH 2 lam T_int).1
      (primalMinimizer x0 h lam), hprim_norm_le2 lam hlam]
  have hlip_oracle : ∀ lam ∈ dualBox 2 2, ∀ i,
      |h i (primalDualOracleNesterov x0 h gradH 2 lam T_int).1 - h i (primalMinimizer x0 h lam)| ≤
        6 * ‖(primalDualOracleNesterov x0 h gradH 2 lam T_int).1 - primalMinimizer x0 h lam‖ :=
    fun lam hlam ↦ hlip_ball3 _ _ ((hxLam_norm lam hlam).trans (by norm_num))
      ((hprim_norm_le2 lam hlam).trans (by norm_num))
  have hexec : IsCuttingPlaneExec (dualBox 2 2)
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH 2 lam T_int).2.1) (boxSepOracle 2) T_outer
      (ellipsoidSeq (by decide) 2
        (fun lam ↦ (primalDualOracleNesterov x0 h gradH 2 lam T_int).2.1)) := by
    refine isCuttingPlaneExec_ellipsoidSeq (by decide) zero_lt_two fun t _ hmem hzero ↦ ?_
    set lamt := (ellipsoidSeq (by decide) 2
      (fun lam ↦ (primalDualOracleNesterov x0 h gradH 2 lam T_int).2.1)).lam t
    have hn := hxLam_norm lamt hmem
    have hsq : ‖(primalDualOracleNesterov x0 h gradH 2 lamt T_int).1‖ ^ 2 ≤ 25 / 4 := by
      nlinarith [norm_nonneg (primalDualOracleNesterov x0 h gradH 2 lamt T_int).1]
    have h1_zero : ((primalDualOracleNesterov x0 h gradH 2 lamt T_int).2.1) 1 = 0 := by
      rw [hzero]; rfl
    rw [primalDualOracleNesterov_grad, constraintVec_apply] at h1_zero
    dsimp only [h, Matrix.cons_val_one, Matrix.cons_val_zero] at h1_zero
    linarith
  have hT_outer_lt : 2 * (2 : ℝ) * ((2 : ℝ) + 1) *
      Real.log (Real.sqrt 2 * 2 / dualSolRadius 2 9 6 beps) < (T_outer : ℝ) := by
    have hl := lt_outerIterBound 2 (1 / (2 * ((2 : ℝ) + 1))) (Real.sqrt 2 * 2)
      (dualSolRadius 2 9 6 beps)
    have heq : ((2 : ℕ) : ℝ) / (1 / (2 * ((2 : ℝ) + 1))) = 2 * (2 : ℝ) * ((2 : ℝ) + 1) := by
      norm_num
    rwa [heq] at hl
  have hout := fastProjection_ellipsoid_isApproxProjection_local hh_conv hh_smooth (by decide)
    one_le_two (by norm_num) (by norm_num) zero_le_two zero_le_one (by norm_num) hε2
    hxStar_mem hxStar_B hH_bound hlamStar_box hstrong hlip_box hlip_oracle le_rfl hT_outer_lt
  exact ⟨hh_conv, hh_smooth, hxStar_mem, hxStar_B, hH_bound, hlamStar_box, hstrong, hrR, hexec,
    hout.1, hout.2⟩

end Papers.arxiv_2109_09835

end
