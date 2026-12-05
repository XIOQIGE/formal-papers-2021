module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, and
   C. Yalçın Kaya, "A Generalized Multivariable Newton Method", arXiv:2103.14774 (v1),
   https://arxiv.org/abs/2103.14774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14774.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bounds on the Asymptotic Error Constant

Coordinatewise second-order Lagrange Taylor expansion, quadratic error bounds for fixed-point
iterations with vanishing Jacobian at a fixed point, limit representation of the asymptotic error
constant, spectral vectors $\mu$ and $\rho$, Rayleigh-quotient square inequalities, spectral bounds
on the asymptotic error constant, specialization to the generalized multivariable Newton method, and
a strict two-dimensional witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `exists_segment_taylor_coordFun`, `exists_segment_hessianQuadVec_eq`,
  `exists_ball_quadBound_fixedPointSeq`, `exists_seq_eventually_hessianQuadVec_fixedPointSeq`,
  `exists_seq_hessianQuadVec_fixedPointSeq`, `exists_seq_tendsto_half_hessianQuadVec_div_norm_sq`,
  `ConvergesQuadraticallyWith.exists_seq_tendsto_half_hessianQuadVec_div_norm_sq`.
- `symmMu`, `symmMu_eq_ite_min_abs`, `symmMu_eq_max_add_max`, `abs_symmMu_sub_le`, `muTuple`,
  `muDiag`, `muTuple_apply_eq_ite_min_abs`, `rhoTuple`, `rhoDiag`,
  `hessianTupleNorm_eq_norm_rhoTuple`, `hessianDiagNorm_eq_norm_rhoDiag`, `continuousAt_rhoTuple`,
  `continuousAt_rhoDiag`, `tendsto_rhoTuple_of_tendsto`, `tendsto_hessianTupleNorm_of_tendsto`,
  `continuousAt_muTuple`, `continuousAt_muDiag`, `tendsto_muTuple_of_tendsto`.
- `symmMu_sq_le_rayleigh_sq_and_le_symmSpectralRadius_sq`,
  `muTuple_sq_le_hessian_rayleigh_sq_and_le_rhoTuple_sq`,
  `norm_muTuple_le_div_norm_sq_and_le_hessianTupleNorm`,
  `half_norm_muDiag_le_and_le_half_hessianDiagNorm`,
  `ConvergesQuadraticallyWith.half_norm_muDiag_le_and_le_half_hessianDiagNorm`,
  `half_norm_muDiag_le_and_le_half_norm_rhoDiag`, `jacobianMatrix_genNewtonStep_eq_zero`,
  `genNewtonSeq_lambda_bounds`, `exists_strict_lambdaBounds_fin2`.

## Source correspondence

Anchored to `gnewton.tex` (`arXiv:2103.14774v1`, Section 4, lines 532–732):
- `\label{prop:multivarLambdaProof}` & `\label{star}`: `exists_segment_taylor_coordFun`,
  `exists_segment_hessianQuadVec_eq`, `exists_ball_quadBound_fixedPointSeq`,
  `exists_seq_eventually_hessianQuadVec_fixedPointSeq`, `exists_seq_hessianQuadVec_fixedPointSeq`,
  `exists_seq_tendsto_half_hessianQuadVec_div_norm_sq`.
- `\label{def:spectral vectors}`, `\label{rem:mu-def}` & `\label{eq:ro-Tg}`:
  `symmMu`, `symmMu_eq_ite_min_abs`, `abs_symmMu_sub_le`, `muTuple`, `muDiag`, `rhoTuple`,
  `rhoDiag`, `hessianTupleNorm_eq_norm_rhoTuple`, `continuousAt_rhoTuple`, `continuousAt_muTuple`.
- `\label{rem:Rayleigh}` & `\label{thm:lambdaBounds}`:
  `symmMu_sq_le_rayleigh_sq_and_le_symmSpectralRadius_sq`,
  `norm_muTuple_le_div_norm_sq_and_le_hessianTupleNorm`,
  `half_norm_muDiag_le_and_le_half_hessianDiagNorm`, `jacobianMatrix_genNewtonStep_eq_zero`,
  `genNewtonSeq_lambda_bounds`.

## Formalization Notes

1. **Existence of the asymptotic error constant in `\label{prop:multivarLambdaProof}`**
   (`arXiv:2103.14774v1`, Section 4, line 551): `g(x^*) = x^*` and `J_g(x^*) = 0` imply the local
   $O$-quadratic bound `‖x^{k+1} - x^*‖ ≤ C ‖x^k - x^*‖²` (`exists_ball_quadBound_fixedPointSeq`),
   but do not alone force `x^k ≠ x^*` or convergence of `‖x^{k+1} - x^*‖ / ‖x^k - x^*‖²` to a limit
   $\lambda$; `HasQuadraticErrorConstant` is therefore made explicit in
   `exists_seq_tendsto_half_hessianQuadVec_div_norm_sq` (matching `\label{thm:lambdaBounds}`,
   line 692; see `counterexample_prop41_oscillating_ratio` in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2103_14774

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff Matrix Matrix.Norms.L2Operator

/-! ### 1. Second-Order Coordinate Taylor Expansion and Local $O$-Quadratic Bound -/

section SecondOrderTaylor

/-- Coordinatewise second-order Lagrange Taylor expansion on a convex set `U`. -/
theorem exists_segment_taylor_coordFun {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_conv : Convex ℝ U) (hg : ∀ y ∈ U, ContDiffAt ℝ 2 g y)
    {xStar x : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) (hx : x ∈ U) (j : Fin m) :
    ∃ ξ ∈ segment ℝ xStar x, ξ ∈ U ∧ ‖ξ - xStar‖ ≤ ‖x - xStar‖ ∧
      coordFun g j x = coordFun g j xStar + fderiv ℝ (coordFun g j) xStar (x - xStar) +
        (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (coordHessian g j ξ *ᵥ (x - xStar).ofLp)) := by
  let v := x - xStar; let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xStar + t • v
  have hc_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c t ∈ segment ℝ xStar x ∧ c t ∈ U ∧ ‖c t - xStar‖ ≤ ‖x - xStar‖ := fun t ht ↦ by
    have hconv_eq : (1 - t) • xStar + t • x = c t := by
      change (1 - t) • xStar + t • x = xStar + t • (x - xStar)
      rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖c t - xStar‖ ≤ ‖x - xStar‖ := by
      change ‖(xStar + t • v) - xStar‖ ≤ ‖v‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    exact ⟨⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, hconv_eq⟩,
      hconv_eq ▸ hU_conv hxStar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), hnorm⟩
  let h := coordFun g j; let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ h (c t) v
  let F : ℝ → ℝ := fun t ↦ h x - h (c t) - (1 - t) * ψ t
  let F' : ℝ → ℝ := fun t ↦ -(1 - t) * (v.ofLp ⬝ᵥ (coordHessian g j (c t) *ᵥ v.ofLp))
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2; let G' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hc_deriv : ∀ t : ℝ, HasDerivAt c v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add xStar
  have hd_1mt : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := fun t ↦ by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hct : ContDiffAt ℝ 2 g (c t) := hg (c t) (hc_seg t ht).2.1
    have hd_h : HasDerivAt (fun s ↦ h (c s)) (ψ t) t :=
      ((contDiffAt_coordFun hct j).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t (hc_deriv t)
    have hd_fderiv : HasDerivAt (fun s ↦ fderiv ℝ h (c s)) (fderiv ℝ (fderiv ℝ h) (c t) v) t :=
      ((contDiffAt_fderiv_coordFun j hct).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        t (hc_deriv t)
    have hd_ψ : HasDerivAt ψ (v.ofLp ⬝ᵥ (coordHessian g j (c t) *ᵥ v.ofLp)) t := by
      simpa only [ψ, h, map_zero, add_zero, fderiv_fderiv_coordFun_eq_dotProduct_mulVec] using
        hd_fderiv.clm_apply (hasDerivAt_const t v)
    exact (((hasDerivAt_const t (h x)).fun_sub hd_h).fun_sub
      ((hd_1mt t).fun_mul hd_ψ)).congr_deriv (by dsimp only [F']; ring)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦
    ((hd_1mt t).pow 2).congr_deriv (by dsimp only [G']; ring)
  obtain ⟨τ, hτ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' zero_lt_one
    (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hF_deriv t ⟨ht.1.le, ht.2.le⟩) G G'
    (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hG_deriv t)
  obtain ⟨hξ_seg, hξ_U, hξ_norm⟩ := hc_seg τ ⟨hτ.1.le, hτ.2.le⟩
  refine ⟨c τ, hξ_seg, hξ_U, hξ_norm, ?_⟩
  have hF0 : F 0 = h x - h xStar - fderiv ℝ h xStar v := by simp [F, ψ, c]
  rw [show G 1 = 0 by norm_num [G], show G 0 = 1 by norm_num [G], show F 1 = 0 by simp [F, c, v],
    hF0] at hratio; dsimp only [F', G'] at hratio
  have hkey : (1 - τ) * ((v.ofLp ⬝ᵥ (coordHessian g j (c τ) *ᵥ v.ofLp)) -
      2 * (h x - h xStar - fderiv ℝ h xStar v)) = 0 := by linarith
  have heq := (mul_eq_zero.mp hkey).resolve_left (sub_ne_zero.mpr hτ.2.ne')
  dsimp only [h, v] at heq; linarith

/-- Coordinatewise Taylor identity `g x = xStar + (1 / 2) • T_g(ξ)_{(x - xStar, …)}` on convex `U`
when `g` is pointwise $C^2$ on `U`, `g xStar = xStar`, and `J_g(xStar) = 0`. -/
theorem exists_segment_hessianQuadVec_eq {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hg : ∀ y ∈ U, ContDiffAt ℝ 2 g y) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ U) (hx : x ∈ U) (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0) :
    ∃ ξ : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, ξ j ∈ segment ℝ xStar x ∧ ξ j ∈ U ∧ ‖ξ j - xStar‖ ≤ ‖x - xStar‖) ∧
        g x = xStar + (1 / 2 : ℝ) • hessianQuadVec g ξ (fun _ ↦ x - xStar) := by
  have hd : DifferentiableAt ℝ g xStar := (hg xStar hxStar).differentiableAt (by norm_num)
  have hfderiv_zero : ∀ j : Fin n, fderiv ℝ (coordFun g j) xStar (x - xStar) = 0 := fun j ↦ by
    rw [fderiv_coordFun_apply hd j (x - xStar), ← toEuclideanCLM_jacobianMatrix hd, hJ, map_zero,
      zero_apply]; rfl
  choose ξ hξ using fun j : Fin n ↦ exists_segment_taylor_coordFun hU_conv hg hxStar hx j
  refine ⟨ξ, fun j ↦ ⟨(hξ j).1, (hξ j).2.1, (hξ j).2.2.1⟩, ?_⟩
  ext j; have hj := (hξ j).2.2.2; rw [coordFun_apply, coordFun_apply, hfix, hfderiv_zero j,
    add_zero] at hj
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hessianQuadVec_apply] using hj

/-- Local $O$-quadratic convergence of `x^{k+1} = g(x^k)` around `g xStar = xStar` when `g` is
$C^2$ at `xStar` and `jacobianMatrix g xStar = 0`. -/
theorem exists_ball_quadBound_fixedPointSeq {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g xStar) (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0) :
    ∃ δ > 0, ∃ C > 0, ∀ x₀ ∈ Metric.ball xStar δ,
      Filter.Tendsto (fixedPointSeq g x₀) Filter.atTop (𝓝 xStar) ∧
        ∀ k, ‖fixedPointSeq g x₀ (k + 1) - xStar‖ ≤ C * ‖fixedPointSeq g x₀ k - xStar‖ ^ 2 := by
  have hev_hess : ∀ᶠ y in 𝓝 xStar,
      ∀ j : Fin n, ‖coordHessian g j y‖ ≤ ‖coordHessian g j xStar‖ + 1 :=
    Filter.eventually_all.mpr fun j ↦ (continuousAt_coordHessian j hg).norm.eventually
      (ge_mem_nhds (lt_add_one ‖coordHessian g j xStar‖))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hg.eventually (by simp)).and hev_hess)
  let U := Metric.ball xStar r
  have hgU : ∀ y ∈ U, ContDiffAt ℝ 2 g y := fun y hy ↦ (hball (Metric.mem_ball.mp hy)).1
  have hhessU : ∀ y ∈ U, ∀ j : Fin n, ‖coordHessian g j y‖ ≤ ‖coordHessian g j xStar‖ + 1 :=
    fun y hy ↦ (hball (Metric.mem_ball.mp hy)).2
  let M : ℝ := Real.sqrt (∑ j : Fin n, (‖coordHessian g j xStar‖ + 1) ^ 2)
  let C : ℝ := (1 / 2 : ℝ) * M + 1; have hC : 0 < C := by positivity
  let δ : ℝ := min r (1 / (2 * C)); have hδ : 0 < δ := lt_min hr (by positivity)
  have hstep : ∀ x ∈ Metric.ball xStar δ, ‖g x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 ∧
      ‖g x - xStar‖ ≤ (1 / 2 : ℝ) * ‖x - xStar‖ ∧ g x ∈ Metric.ball xStar δ := fun x hx ↦ by
    have hx_U : x ∈ U := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_dist : ‖x - xStar‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    obtain ⟨ξ, hξ, hgx⟩ := exists_segment_hessianQuadVec_eq (convex_ball xStar r) hgU
      (Metric.mem_ball_self hr) hx_U hfix hJ
    have htuple_le : hessianTupleNorm g ξ ≤ M := by
      rw [hessianTupleNorm_def]; exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hhessU (ξ j) (hξ j).2.1 j) 2)
    have hquad : ‖g x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 := by
      rw [show g x - xStar = (1 / 2 : ℝ) • hessianQuadVec g ξ (fun _ ↦ x - xStar) by
          rw [hgx, add_sub_cancel_left], norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hq1 := norm_hessianQuadVec_const_le g ξ (x - xStar)
      have hq2 := mul_le_mul_of_nonneg_left htuple_le (sq_nonneg ‖x - xStar‖)
      dsimp only [C]; linarith [sq_nonneg ‖x - xStar‖]
    have hc_le : C * ‖x - xStar‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hx_dist.le.trans (min_le_right _ _)) hC.le).trans_eq
        (by field_simp [hC.ne'])
    exact ⟨hquad, by nlinarith [norm_nonneg (x - xStar)],
      by rw [Metric.mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (x - xStar)]⟩
  refine ⟨δ, hδ, C, hC, fun x₀ hx₀ ↦ ?_⟩
  have hmem : ∀ k, fixedPointSeq g x₀ k ∈ Metric.ball xStar δ := fun k ↦ by
    induction k with
    | zero => simpa only [fixedPointSeq_zero] using hx₀
    | succ k ih => simpa only [fixedPointSeq_succ] using (hstep _ ih).2.2
  have hpow : ∀ k, ‖fixedPointSeq g x₀ k - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [fixedPointSeq_succ]; linarith [(hstep _ (hmem k)).2.1,
        show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖) =
          (1 / 2 : ℝ) ^ (k + 1) * ‖x₀ - xStar‖ by ring]
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_),
    fun k ↦ by simpa only [fixedPointSeq_succ] using (hstep _ (hmem k)).1⟩
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖x₀ - xStar‖
end SecondOrderTaylor

/-! ### 2. Asymptotic Error Constant Taylor Limit -/

section AsymptoticErrorLimit
variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xStar x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}

/-- Eventual coordinatewise Taylor identity along `fixedPointSeq g x₀` converging to `xStar`. -/
theorem exists_seq_eventually_hessianQuadVec_fixedPointSeq (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0)
    (htend : Filter.Tendsto (fixedPointSeq g x₀) Filter.atTop (𝓝 xStar)) :
    ∃ ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 xStar)) ∧
        ∀ᶠ k in Filter.atTop, (∀ j, ξ k j ∈ segment ℝ xStar (fixedPointSeq g x₀ k)) ∧
          fixedPointSeq g x₀ (k + 1) = xStar + (1 / 2 : ℝ) •
            hessianQuadVec g (ξ k) (fun _ ↦ fixedPointSeq g x₀ k - xStar) := by
  obtain ⟨r, hr, hg_ball⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  let U := Metric.ball xStar r; have hxStar_U : xStar ∈ U := Metric.mem_ball_self hr
  have hgU : ∀ y ∈ U, ContDiffAt ℝ 2 g y := fun y hy ↦ hg_ball (Metric.mem_ball.mp hy)
  have hstep : ∀ k : ℕ, ∃ ζ : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, ‖ζ j - xStar‖ ≤ ‖fixedPointSeq g x₀ k - xStar‖) ∧
        (fixedPointSeq g x₀ k ∈ U → (∀ j, ζ j ∈ segment ℝ xStar (fixedPointSeq g x₀ k)) ∧
          fixedPointSeq g x₀ (k + 1) = xStar + (1 / 2 : ℝ) •
            hessianQuadVec g ζ (fun _ ↦ fixedPointSeq g x₀ k - xStar)) := fun k ↦ by
    by_cases hk : fixedPointSeq g x₀ k ∈ U
    · obtain ⟨ζ, hζ, heq⟩ :=
        exists_segment_hessianQuadVec_eq (convex_ball xStar r) hgU hxStar_U hk hfix hJ
      exact ⟨ζ, fun j ↦ (hζ j).2.2, fun _ ↦ ⟨fun j ↦ (hζ j).1, by rwa [fixedPointSeq_succ]⟩⟩
    · refine ⟨fun _ ↦ xStar, fun _ ↦ ?_, fun hkU ↦ absurd hkU hk⟩
      rw [sub_self, norm_zero]; exact norm_nonneg _
  choose ξ hξ using hstep
  refine ⟨ξ, fun j ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hξ k).1 j) (tendsto_iff_norm_sub_tendsto_zero.mp htend)),
    (htend.eventually (Metric.isOpen_ball.mem_nhds hxStar_U)).mono fun k hk ↦ (hξ k).2 hk⟩

/-- Global-$C^2$ coordinatewise Taylor identity for every `k : ℕ` along `fixedPointSeq g x₀`. -/
theorem exists_seq_hessianQuadVec_fixedPointSeq (hg : ContDiff ℝ 2 g) (hfix : g xStar = xStar)
    (hJ : jacobianMatrix g xStar = 0)
    (htend : Filter.Tendsto (fixedPointSeq g x₀) Filter.atTop (𝓝 xStar)) :
    ∃ ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 xStar)) ∧
        ∀ k, (∀ j, ξ k j ∈ segment ℝ xStar (fixedPointSeq g x₀ k)) ∧
          fixedPointSeq g x₀ (k + 1) = xStar + (1 / 2 : ℝ) •
            hessianQuadVec g (ξ k) (fun _ ↦ fixedPointSeq g x₀ k - xStar) := by
  choose ξ hξ using fun k : ℕ ↦ exists_segment_hessianQuadVec_eq convex_univ
    (fun _ _ ↦ hg.contDiffAt) (Set.mem_univ xStar) (Set.mem_univ (fixedPointSeq g x₀ k)) hfix hJ
  refine ⟨ξ, fun j ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ((hξ k).1 j).2.2) (tendsto_iff_norm_sub_tendsto_zero.mp htend)),
    fun k ↦ ⟨fun j ↦ ((hξ k).1 j).1, by rw [fixedPointSeq_succ, (hξ k).2]⟩⟩

/-- Second-order Taylor limit formula for the asymptotic error constant `lam` of
`fixedPointSeq g x₀` at `xStar`. -/
theorem exists_seq_tendsto_half_hessianQuadVec_div_norm_sq (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0)
    (hlam : HasQuadraticErrorConstant (fixedPointSeq g x₀) xStar lam) :
    ∃ ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 xStar)) ∧
        Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) *
          (‖hessianQuadVec g (ξ k) (fun _ ↦ fixedPointSeq g x₀ k - xStar)‖ /
            ‖fixedPointSeq g x₀ k - xStar‖ ^ 2)) Filter.atTop (𝓝 lam) := by
  obtain ⟨htend, _, _, hlim⟩ := (hasQuadraticErrorConstant_iff _ _ _).mp hlam
  obtain ⟨ξ, hξ_tend, hev⟩ := exists_seq_eventually_hessianQuadVec_fixedPointSeq hg hfix hJ htend
  refine ⟨ξ, hξ_tend, hlim.congr' (hev.mono fun k hk ↦ ?_)⟩
  rw [show fixedPointSeq g x₀ (k + 1) - xStar =
      (1 / 2 : ℝ) • hessianQuadVec g (ξ k) (fun _ ↦ fixedPointSeq g x₀ k - xStar) by
      rw [hk.2, add_sub_cancel_left], norm_smul, Real.norm_of_nonneg (by norm_num), mul_div_assoc]

/-- Specialization of `exists_seq_tendsto_half_hessianQuadVec_div_norm_sq` to
`ConvergesQuadraticallyWith`. -/
theorem ConvergesQuadraticallyWith.exists_seq_tendsto_half_hessianQuadVec_div_norm_sq
    (h : ConvergesQuadraticallyWith (fixedPointSeq g x₀) xStar lam) (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0) :
    ∃ ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 xStar)) ∧
        Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) *
          (‖hessianQuadVec g (ξ k) (fun _ ↦ fixedPointSeq g x₀ k - xStar)‖ /
            ‖fixedPointSeq g x₀ k - xStar‖ ^ 2)) Filter.atTop (𝓝 lam) :=
  Papers.arxiv_2103_14774.exists_seq_tendsto_half_hessianQuadVec_div_norm_sq
    hg hfix hJ h.hasQuadraticErrorConstant
end AsymptoticErrorLimit

/-! ### 3. Spectral Vectors $\mu$ and $\rho$ and Continuity -/

section SymmMuDefs
variable {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}

/-- Lower Rayleigh-modulus quantity for a real symmetric `n × n` matrix (`n ≠ 0`). -/
noncomputable def symmMu (hA : A.IsSymm) : ℝ :=
  if symmMinEigenvalue hA < 0 ∧ 0 < symmMaxEigenvalue hA then 0
  else if 0 ≤ symmMinEigenvalue hA then symmMinEigenvalue hA else |symmMaxEigenvalue hA|
theorem symmMu_def (hA : A.IsSymm) :
    symmMu hA = if symmMinEigenvalue hA < 0 ∧ 0 < symmMaxEigenvalue hA then 0
      else if 0 ≤ symmMinEigenvalue hA then symmMinEigenvalue hA else |symmMaxEigenvalue hA| := by
  rfl
/-- When `λ_{\mathrm{min}}(A) < 0 < λ_{\mathrm{max}}(A)`, `symmMu hA = 0`. -/
theorem symmMu_of_neg_pos (hA : A.IsSymm) (hmin : symmMinEigenvalue hA < 0)
    (hmax : 0 < symmMaxEigenvalue hA) : symmMu hA = 0 := by
  rw [symmMu_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmin, hmax⟩ h]
/-- When `0 ≤ λ_{\mathrm{min}}(A)`, `symmMu hA = λ_{\mathrm{min}}(A)`. -/
theorem symmMu_of_min_nonneg (hA : A.IsSymm) (hmin : 0 ≤ symmMinEigenvalue hA) :
    symmMu hA = symmMinEigenvalue hA := by
  rw [symmMu_def]; split_ifs with h1 <;> [linarith [h1.1]; rfl]
/-- When `λ_{\mathrm{max}}(A) ≤ 0`, `symmMu hA = |λ_{\mathrm{max}}(A)|`. -/
theorem symmMu_of_max_nonpos (hA : A.IsSymm) (hmax : symmMaxEigenvalue hA ≤ 0) :
    symmMu hA = |symmMaxEigenvalue hA| := by
  rw [symmMu_def]; split_ifs with h1
  · linarith [h1.2]
  · rw [abs_of_nonpos hmax]; linarith [symmMinEigenvalue_le_symmMaxEigenvalue hA]
  · rfl
/-- `symmMu hA` is nonnegative for every real symmetric matrix `A`. -/
theorem symmMu_nonneg (hA : A.IsSymm) : 0 ≤ symmMu hA := by
  rw [symmMu_def]; split_ifs with _ h2 <;> [exact le_rfl; exact h2; exact abs_nonneg _]
/-- Equivalent `min |λ_{\mathrm{min}}(A)| |λ_{\mathrm{max}}(A)|` formula for `symmMu hA`. -/
theorem symmMu_eq_ite_min_abs (hA : A.IsSymm) :
    symmMu hA = if symmMinEigenvalue hA < 0 ∧ 0 < symmMaxEigenvalue hA then 0
      else min |symmMinEigenvalue hA| |symmMaxEigenvalue hA| := by
  have hab := symmMinEigenvalue_le_symmMaxEigenvalue hA
  rw [symmMu_def]; split_ifs with h1 h2
  · rfl
  · rw [abs_of_nonneg h2, abs_of_nonneg (h2.trans hab), min_eq_left hab]
  · have hmin_neg : symmMinEigenvalue hA < 0 := lt_of_not_ge h2
    have hmax_np : symmMaxEigenvalue hA ≤ 0 := le_of_not_gt fun hpos ↦ h1 ⟨hmin_neg, hpos⟩
    rw [abs_of_neg hmin_neg, abs_of_nonpos hmax_np, min_eq_right (neg_le_neg hab)]
/-- Closed-form sum of nonnegative eigenvalue parts for `symmMu hA`. -/
theorem symmMu_eq_max_add_max (hA : A.IsSymm) :
    symmMu hA = max (symmMinEigenvalue hA) 0 + max (-symmMaxEigenvalue hA) 0 := by
  have hab := symmMinEigenvalue_le_symmMaxEigenvalue hA
  rw [symmMu_def]; split_ifs with h1 h2
  · rw [max_eq_right h1.1.le, max_eq_right (by linarith [h1.2]), add_zero]
  · rw [max_eq_left h2, max_eq_right (by linarith), add_zero]
  · have hmin_neg : symmMinEigenvalue hA < 0 := lt_of_not_ge h2
    have hmax_np : symmMaxEigenvalue hA ≤ 0 := le_of_not_gt fun hpos ↦ h1 ⟨hmin_neg, hpos⟩
    rw [abs_of_nonpos hmax_np, max_eq_right hmin_neg.le, max_eq_left (neg_nonneg.mpr hmax_np),
      zero_add]
private lemma symmMu_sub_le (hA : A.IsSymm) (hB : B.IsSymm) : symmMu hA - symmMu hB ≤ ‖A - B‖ := by
  have hB_eq := symmMu_eq_max_add_max hB
  have hB_min : symmMinEigenvalue hB ≤ symmMu hB := by
    linarith [le_max_left (symmMinEigenvalue hB) 0, le_max_right (-symmMaxEigenvalue hB) 0]
  have hB_max : -symmMaxEigenvalue hB ≤ symmMu hB := by
    linarith [le_max_right (symmMinEigenvalue hB) 0, le_max_left (-symmMaxEigenvalue hB) 0]
  have hB_nn : 0 ≤ symmMu hB := symmMu_nonneg hB
  rw [symmMu_def]; split_ifs with h1 h2
  · linarith [norm_nonneg (A - B)]
  · linarith [le_abs_self (symmMinEigenvalue hA - symmMinEigenvalue hB),
      abs_symmMinEigenvalue_sub_le hA hB]
  · rw [abs_of_nonpos (le_of_not_gt fun hpos ↦ h1 ⟨lt_of_not_ge h2, hpos⟩)]
    linarith [neg_abs_le (symmMaxEigenvalue hA - symmMaxEigenvalue hB),
      abs_symmMaxEigenvalue_sub_le hA hB]
/-- Weyl-type Lipschitz perturbation bound `|symmMu hA - symmMu hB| ≤ ‖A - B‖`. -/
theorem abs_symmMu_sub_le (hA : A.IsSymm) (hB : B.IsSymm) : |symmMu hA - symmMu hB| ≤ ‖A - B‖ := by
  rw [abs_sub_le_iff]; exact ⟨symmMu_sub_le hA hB, by rw [norm_sub_rev]; exact symmMu_sub_le hB hA⟩
end SymmMuDefs

section MuTupleDefs
variable {n : ℕ} [NeZero n] (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Spectral vector `μ(x¹, …, xⁿ) ∈ ℝⁿ_+` with `j`-th coordinate `symmMu` of `∇²g_j(xʲ)`. -/
noncomputable def muTuple (x : Fin n → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if h : (coordHessian g j (x j)).IsSymm then symmMu h else 0
theorem muTuple_def (x : Fin n → EuclideanSpace ℝ (Fin n)) : muTuple g x =
    WithLp.toLp 2 fun j ↦ if h : (coordHessian g j (x j)).IsSymm then symmMu h else 0 := by rfl
@[simp, grind =] theorem muTuple_apply (x : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (muTuple g x).ofLp j = if h : (coordHessian g j (x j)).IsSymm then symmMu h else 0 := by rfl
/-- Diagonal shorthand `μ(z) := μ(z, …, z)` evaluating every coordinate of `muTuple` at `z`. -/
noncomputable def muDiag (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  muTuple g (fun _ ↦ z)
theorem muDiag_def (z : EuclideanSpace ℝ (Fin n)) : muDiag g z = muTuple g (fun _ ↦ z) := by rfl
@[simp, grind =] theorem muDiag_apply (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (muDiag g z).ofLp j = if h : (coordHessian g j z).IsSymm then symmMu h else 0 := by rfl
/-- Every coordinate of `muTuple g x` is nonnegative. -/
theorem muTuple_apply_nonneg (x : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ (muTuple g x).ofLp j := by
  rw [muTuple_apply]; split_ifs with h <;> [exact symmMu_nonneg h; exact le_rfl]
/-- Every coordinate of `muDiag g z` is nonnegative. -/
theorem muDiag_apply_nonneg (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ (muDiag g z).ofLp j := muTuple_apply_nonneg g (fun _ ↦ z) j
end MuTupleDefs

section MuTupleLemmas
variable {n : ℕ} [NeZero n] {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Evaluation of `(muTuple g x).ofLp j` when `coordHessian g j (x j)` is symmetric. -/
theorem muTuple_apply_of_isSymm {x : Fin n → EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (h : (coordHessian g j (x j)).IsSymm) : (muTuple g x).ofLp j = symmMu h := by
  simp [muTuple_apply, h]
/-- Evaluation of `(muTuple g x).ofLp j` when `g` is $C^2$ at `x j`. -/
theorem muTuple_apply_of_contDiffAt {x : Fin n → EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hg : ContDiffAt ℝ 2 g (x j)) : (muTuple g x).ofLp j = symmMu (coordHessian_isSymm j hg) :=
  muTuple_apply_of_isSymm (coordHessian_isSymm j hg)
/-- Evaluation of `(muDiag g z).ofLp j` when `g` is $C^2$ at `z`. -/
theorem muDiag_apply_of_contDiffAt {z : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hg : ContDiffAt ℝ 2 g z) : (muDiag g z).ofLp j = symmMu (coordHessian_isSymm j hg) :=
  muTuple_apply_of_contDiffAt hg
/-- Equivalent `min`-of-absolute-eigenvalues formula for `(muTuple g x).ofLp j` under $C^2$. -/
theorem muTuple_apply_eq_ite_min_abs {x : Fin n → EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hg : ContDiffAt ℝ 2 g (x j)) : (muTuple g x).ofLp j =
      if symmMinEigenvalue (coordHessian_isSymm j hg) < 0 ∧
          0 < symmMaxEigenvalue (coordHessian_isSymm j hg) then 0
      else min |symmMinEigenvalue (coordHessian_isSymm j hg)|
        |symmMaxEigenvalue (coordHessian_isSymm j hg)| := by
  rw [muTuple_apply_of_contDiffAt hg, symmMu_eq_ite_min_abs]
end MuTupleLemmas

section RhoTupleDefs
variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Spectral-radius vector `ρ(x¹, …, xⁿ) ∈ ℝⁿ_+` with `j`-th coordinate `‖∇²g_j(xʲ)‖`. -/
noncomputable def rhoTuple (x : Fin n → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ‖coordHessian g j (x j)‖
theorem rhoTuple_def (x : Fin n → EuclideanSpace ℝ (Fin n)) :
    rhoTuple g x = WithLp.toLp 2 fun j ↦ ‖coordHessian g j (x j)‖ := by rfl
@[simp, grind =] theorem rhoTuple_apply (x : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (rhoTuple g x).ofLp j = ‖coordHessian g j (x j)‖ := by rfl
/-- Diagonal shorthand `ρ(z) := ρ(z, …, z)` evaluating every coordinate of `rhoTuple` at `z`. -/
noncomputable def rhoDiag (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  rhoTuple g (fun _ ↦ z)
theorem rhoDiag_def (z : EuclideanSpace ℝ (Fin n)) : rhoDiag g z = rhoTuple g (fun _ ↦ z) := by rfl
@[simp, grind =] theorem rhoDiag_apply (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (rhoDiag g z).ofLp j = ‖coordHessian g j z‖ := by rfl
/-- Norm identity `‖T_g(x¹, …, xⁿ)‖ = ‖ρ(x¹, …, xⁿ)‖`. -/
theorem hessianTupleNorm_eq_norm_rhoTuple (x : Fin n → EuclideanSpace ℝ (Fin n)) :
    hessianTupleNorm g x = ‖rhoTuple g x‖ := by
  rw [hessianTupleNorm_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rhoTuple_apply, Real.norm_eq_abs, sq_abs]
/-- Diagonal norm identity `‖T_g(z)‖ = ‖ρ(z)‖`. -/
theorem hessianDiagNorm_eq_norm_rhoDiag (z : EuclideanSpace ℝ (Fin n)) :
    hessianDiagNorm g z = ‖rhoDiag g z‖ := by
  rw [hessianDiagNorm_def, rhoDiag_def, hessianTupleNorm_eq_norm_rhoTuple]
end RhoTupleDefs

section SpectralVectorContinuity
variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Under $C^2$ regularity at `x j`, `(rhoTuple g x).ofLp j` equals `\mathrm{SR}(∇²g_j(xʲ))`. -/
theorem rhoTuple_apply_eq_symmSpectralRadius [NeZero n]
    {x : Fin n → EuclideanSpace ℝ (Fin n)} {j : Fin n} (hg : ContDiffAt ℝ 2 g (x j)) :
    (rhoTuple g x).ofLp j = symmSpectralRadius (coordHessian_isSymm j hg) := by
  rw [rhoTuple_apply, norm_eq_symmSpectralRadius (coordHessian_isSymm j hg)]
/-- Under $C^2$ regularity at `z`, `(rhoDiag g z).ofLp j` equals `\mathrm{SR}(∇²g_j(z))`. -/
theorem rhoDiag_apply_eq_symmSpectralRadius [NeZero n]
    {z : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hg : ContDiffAt ℝ 2 g z) :
    (rhoDiag g z).ofLp j = symmSpectralRadius (coordHessian_isSymm j hg) :=
  rhoTuple_apply_eq_symmSpectralRadius hg
/-- Continuity of `rhoTuple g` at `x` when `g` is $C^2$ at each `x j`. -/
theorem continuousAt_rhoTuple {x : Fin n → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j, ContDiffAt ℝ 2 g (x j)) : ContinuousAt (rhoTuple g) x :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt.comp <| continuousAt_pi.mpr fun j ↦
    (show ContinuousAt ((coordHessian g j) ∘ fun y ↦ y j) x from
      ContinuousAt.comp (continuousAt_coordHessian j (hg j)) (continuous_apply j).continuousAt).norm
/-- Continuity of `rhoDiag g` at `z` when `g` is $C^2$ at `z`. -/
theorem continuousAt_rhoDiag {z : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g z) :
    ContinuousAt (rhoDiag g) z :=
  (continuousAt_rhoTuple (fun _ ↦ hg)).comp (continuousAt_pi.mpr fun _ ↦ continuousAt_id)
/-- Sequential continuity `rhoTuple g (ξ k) → rhoDiag g z` when `ξ k j → z`. -/
theorem tendsto_rhoTuple_of_tendsto {z : EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g z)
    (hξ : ∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun k ↦ rhoTuple g (ξ k)) Filter.atTop (𝓝 (rhoDiag g z)) :=
  (continuousAt_rhoTuple (fun _ ↦ hg)).tendsto.comp (tendsto_pi_nhds.mpr hξ)
/-- Sequential continuity `hessianTupleNorm g (ξ k) → hessianDiagNorm g z` when `ξ k j → z`. -/
theorem tendsto_hessianTupleNorm_of_tendsto {z : EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g z)
    (hξ : ∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun k ↦ hessianTupleNorm g (ξ k)) Filter.atTop (𝓝 (hessianDiagNorm g z)) := by
  simp_rw [hessianTupleNorm_eq_norm_rhoTuple, hessianDiagNorm_eq_norm_rhoDiag]
  exact (tendsto_rhoTuple_of_tendsto hg hξ).norm

/-- Continuity of `muTuple g` at `x` when `g` is $C^2$ at each `x j`. -/
theorem continuousAt_muTuple [NeZero n] {x : Fin n → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j, ContDiffAt ℝ 2 g (x j)) : ContinuousAt (muTuple g) x := by
  have hcoord : ∀ j : Fin n, ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      if h : (coordHessian g j w).IsSymm then symmMu h else 0) (x j) := fun j ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hev : ∀ᶠ w in 𝓝 (x j), ‖(if h : (coordHessian g j w).IsSymm then symmMu h else 0) -
        (if h : (coordHessian g j (x j)).IsSymm then symmMu h else 0)‖ ≤
          ‖coordHessian g j w - coordHessian g j (x j)‖ := by
      filter_upwards [(hg j).eventually (by simp)] with w hw
      have hSw := coordHessian_isSymm j hw; have hSx := coordHessian_isSymm j (hg j)
      simp only [hSw, hSx, ↓reduceDIte, Real.norm_eq_abs]; exact abs_symmMu_sub_le hSw hSx
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev
      (tendsto_iff_norm_sub_tendsto_zero.mp (continuousAt_coordHessian j (hg j)))
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt.comp <|
    continuousAt_pi.mpr fun j ↦ show ContinuousAt
      ((fun w ↦ if h : (coordHessian g j w).IsSymm then symmMu h else 0) ∘ fun y ↦ y j) x from
        ContinuousAt.comp (hcoord j) (continuous_apply j).continuousAt
/-- Continuity of `muDiag g` at `z` when `g` is $C^2$ at `z`. -/
theorem continuousAt_muDiag [NeZero n] {z : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g z) :
    ContinuousAt (muDiag g) z :=
  (continuousAt_muTuple (fun _ ↦ hg)).comp (continuousAt_pi.mpr fun _ ↦ continuousAt_id)
/-- Sequential continuity `muTuple g (ξ k) → muDiag g z` when `ξ k j → z`. -/
theorem tendsto_muTuple_of_tendsto [NeZero n] {z : EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g z)
    (hξ : ∀ j, Filter.Tendsto (fun k ↦ ξ k j) Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun k ↦ muTuple g (ξ k)) Filter.atTop (𝓝 (muDiag g z)) :=
  (continuousAt_muTuple (fun _ ↦ hg)).tendsto.comp (tendsto_pi_nhds.mpr hξ)
end SpectralVectorContinuity

/-! ### 4. Rayleigh Quotient Bounds and Asymptotic Error Constant Bounds -/

section RayleighAndLambdaBounds
variable {n : ℕ} [NeZero n] {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xStar x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}

/-- Squared Rayleigh-quotient bounds `(symmMu hA)² ≤ (uᵀ A u)² / ‖u‖⁴ ≤ \mathrm{SR}(A)²`. -/
theorem symmMu_sq_le_rayleigh_sq_and_le_symmSpectralRadius_sq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    (symmMu hA) ^ 2 ≤ (u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) ^ 2 / ‖u‖ ^ 4 ∧
      (u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) ^ 2 / ‖u‖ ^ 4 ≤ (symmSpectralRadius hA) ^ 2 := by
  let a := symmMinEigenvalue hA; let b := symmMaxEigenvalue hA
  let q := (u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) / ‖u‖ ^ 2
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hab : a ≤ b := symmMinEigenvalue_le_symmMaxEigenvalue hA
  have hq : q ∈ Set.Icc a b := ⟨(le_div_iff₀ hu2).mpr (symmMinEigenvalue_mul_norm_sq_le hA u),
    (div_le_iff₀ hu2).mpr (dotProduct_mulVec_le_symmMaxEigenvalue_mul_norm_sq hA u)⟩
  rw [← show q ^ 2 = (u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) ^ 2 / ‖u‖ ^ 4 by rw [div_pow, ← pow_mul]]
  by_cases ha : 0 ≤ a
  · have hsr : symmSpectralRadius hA = b := by
      rw [symmSpectralRadius_def]; change max |a| |b| = b
      rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab), max_eq_right hab]
    rw [symmMu_of_min_nonneg hA ha, hsr]; exact sq_bounds_of_nonneg ha hab hq
  · by_cases hb : b ≤ 0
    · have hmu : (symmMu hA) ^ 2 = b ^ 2 := by rw [symmMu_of_max_nonpos hA hb]; exact sq_abs b
      have hsr : (symmSpectralRadius hA) ^ 2 = a ^ 2 := by
        rw [symmSpectralRadius_def]; change (max |a| |b|) ^ 2 = a ^ 2
        rw [abs_of_nonpos (hab.trans hb), abs_of_nonpos hb, max_eq_left (neg_le_neg hab), neg_sq]
      rw [hmu, hsr]; exact sq_bounds_of_nonpos hab hb hq
    · have ha_neg : a < 0 := lt_of_not_ge ha; have hb_pos : 0 < b := lt_of_not_ge hb
      rw [show (symmMu hA) ^ 2 = 0 by rw [symmMu_of_neg_pos hA ha_neg hb_pos, sq]; ring,
        symmSpectralRadius_def]
      exact sq_bounds_of_neg_pos ha_neg hb_pos hq

/-- Coordinatewise squared Rayleigh-quotient bounds for `muTuple` and `rhoTuple` along `u ≠ 0`. -/
theorem muTuple_sq_le_hessian_rayleigh_sq_and_le_rhoTuple_sq
    {x : Fin n → EuclideanSpace ℝ (Fin n)} (hg : ∀ j, ContDiffAt ℝ 2 g (x j))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (j : Fin n) :
    ((muTuple g x).ofLp j) ^ 2 ≤ (u.ofLp ⬝ᵥ (coordHessian g j (x j) *ᵥ u.ofLp)) ^ 2 / ‖u‖ ^ 4 ∧
      (u.ofLp ⬝ᵥ (coordHessian g j (x j) *ᵥ u.ofLp)) ^ 2 / ‖u‖ ^ 4 ≤
        ((rhoTuple g x).ofLp j) ^ 2 := by
  rw [muTuple_apply_of_contDiffAt (hg j), rhoTuple_apply_eq_symmSpectralRadius (hg j)]
  exact symmMu_sq_le_rayleigh_sq_and_le_symmSpectralRadius_sq (coordHessian_isSymm j (hg j)) hu

/-- Euclidean norm bounds `‖μ(x)‖ ≤ ‖T_g(x)_{(u, …, u)}‖ / ‖u‖² ≤ ‖T_g(x)‖` for nonzero `u`. -/
theorem norm_muTuple_le_div_norm_sq_and_le_hessianTupleNorm
    {x : Fin n → EuclideanSpace ℝ (Fin n)} (hg : ∀ j, ContDiffAt ℝ 2 g (x j))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ‖muTuple g x‖ ≤ ‖hessianQuadVec g x (fun _ ↦ u)‖ / ‖u‖ ^ 2 ∧
      ‖hessianQuadVec g x (fun _ ↦ u)‖ / ‖u‖ ^ 2 ≤ hessianTupleNorm g x := by
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  refine ⟨?_, (div_le_iff₀' hu2).mpr (norm_hessianQuadVec_const_le g x u)⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), div_pow, ← pow_mul, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hessianQuadVec_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact (muTuple_sq_le_hessian_rayleigh_sq_and_le_rhoTuple_sq hg hu j).1

/-- Spectral bounds `(1 / 2) * ‖μ(xStar)‖ ≤ lam ≤ (1 / 2) * ‖T_g(xStar)‖` on `lam`. -/
theorem half_norm_muDiag_le_and_le_half_hessianDiagNorm (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0)
    (hlam : HasQuadraticErrorConstant (fixedPointSeq g x₀) xStar lam) :
    (1 / 2 : ℝ) * ‖muDiag g xStar‖ ≤ lam ∧ lam ≤ (1 / 2 : ℝ) * hessianDiagNorm g xStar := by
  obtain ⟨_, hne, _, _⟩ := (hasQuadraticErrorConstant_iff _ _ _).mp hlam
  obtain ⟨ξ, hξ_tend, hlim_mid⟩ :=
    exists_seq_tendsto_half_hessianQuadVec_div_norm_sq hg hfix hJ hlam
  have hev_c2 : ∀ᶠ k in Filter.atTop, ∀ j : Fin n, ContDiffAt ℝ 2 g (ξ k j) :=
    Filter.eventually_all.mpr fun j ↦ (hξ_tend j).eventually (hg.eventually (by simp))
  have hev_bd := hev_c2.mono fun k hk ↦ by
    obtain ⟨hlow, hup⟩ :=
      norm_muTuple_le_div_norm_sq_and_le_hessianTupleNorm hk (sub_ne_zero.mpr (hne k))
    exact And.intro (mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact ⟨le_of_tendsto_of_tendsto
      ((tendsto_muTuple_of_tendsto hg hξ_tend).norm.const_mul (1 / 2 : ℝ)) hlim_mid
      (hev_bd.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hlim_mid
      ((tendsto_hessianTupleNorm_of_tendsto hg hξ_tend).const_mul (1 / 2 : ℝ))
      (hev_bd.mono fun _ h ↦ h.2)⟩
/-- Specialization of `half_norm_muDiag_le_and_le_half_hessianDiagNorm` to
`ConvergesQuadraticallyWith`. -/
theorem ConvergesQuadraticallyWith.half_norm_muDiag_le_and_le_half_hessianDiagNorm
    (h : ConvergesQuadraticallyWith (fixedPointSeq g x₀) xStar lam) (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0) :
    (1 / 2 : ℝ) * ‖muDiag g xStar‖ ≤ lam ∧ lam ≤ (1 / 2 : ℝ) * hessianDiagNorm g xStar :=
  Papers.arxiv_2103_14774.half_norm_muDiag_le_and_le_half_hessianDiagNorm
    hg hfix hJ h.hasQuadraticErrorConstant
/-- Spectral-radius vector form `(1 / 2) * ‖μ(xStar)‖ ≤ lam ≤ (1 / 2) * ‖ρ(xStar)‖`. -/
theorem half_norm_muDiag_le_and_le_half_norm_rhoDiag (hg : ContDiffAt ℝ 2 g xStar)
    (hfix : g xStar = xStar) (hJ : jacobianMatrix g xStar = 0)
    (hlam : HasQuadraticErrorConstant (fixedPointSeq g x₀) xStar lam) :
    (1 / 2 : ℝ) * ‖muDiag g xStar‖ ≤ lam ∧ lam ≤ (1 / 2 : ℝ) * ‖rhoDiag g xStar‖ := by
  rw [← hessianDiagNorm_eq_norm_rhoDiag]
  exact half_norm_muDiag_le_and_le_half_hessianDiagNorm hg hfix hJ hlam
end RayleighAndLambdaBounds

section GenNewtonLambdaBounds
variable {n : ℕ} {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xStar x₀ : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ lam : ℝ}

/-- Under `GenNewtonAssumptions`, `xStar` is a fixed point of
`genNewtonStep f s (Metric.ball xStar r)` with vanishing Jacobian matrix `0`. -/
theorem jacobianMatrix_genNewtonStep_eq_zero (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) :
    genNewtonStep f s (Metric.ball xStar r) xStar = xStar ∧
      jacobianMatrix (genNewtonStep f s (Metric.ball xStar r)) xStar = 0 := by
  let D₁ := Metric.ball xStar r; let g := genNewtonStep f s D₁
  obtain ⟨h0, _, h2, _⟩ := (genNewtonAssumptions_iff f s xStar r γ₁ γ₂ β₁ β₂).mp h
  obtain ⟨hr, hfxStar, _⟩ := (assumptionH0_iff f xStar r).mp h0
  obtain ⟨_, hsHomeo, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s D₁ _).mp hsHomeo
  have hfix : g xStar = xStar :=
    genNewtonStep_eq_self_of_eq_zero hbij.injOn (Metric.mem_ball_self hr) hfxStar
  obtain ⟨δ, hδ, C, hC, _, hconv⟩ := exists_ball_quadConv_genNewtonSeq h
  have hquad : ∀ x ∈ Metric.ball xStar δ, ‖g x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 := fun x hx ↦ by
    simpa only [genNewtonSeq_succ, genNewtonSeq_zero] using (hconv x hx).2.1 0
  have hfderiv : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      xStar := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds xStar (lt_min hδ (div_pos hε hC))] with x hx
    have hx_δ : x ∈ Metric.ball xStar δ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_dist : ‖x - xStar‖ < min δ (ε / C) := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    have hc_le : C * ‖x - xStar‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left (hx_dist.le.trans (min_le_right _ _)) hC.le).trans_eq
        (mul_div_cancel₀ ε hC.ne')
    rw [hfix, zero_apply, sub_zero]; nlinarith [hquad x hx_δ, norm_nonneg (x - xStar)]
  refine ⟨hfix, EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ?_⟩
  rw [toEuclideanCLM_jacobianMatrix hfderiv.differentiableAt, hfderiv.fderiv, map_zero]

/-- Spectral bounds on the asymptotic error constant `lam` of
`genNewtonSeq f s (Metric.ball xStar r) x₀` when the step map is $C^2$ at `xStar`. -/
theorem genNewtonSeq_lambda_bounds [NeZero n] (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂)
    (hg : ContDiffAt ℝ 2 (genNewtonStep f s (Metric.ball xStar r)) xStar)
    (hlam : HasQuadraticErrorConstant (genNewtonSeq f s (Metric.ball xStar r) x₀) xStar lam) :
    (1 / 2 : ℝ) * ‖muDiag (genNewtonStep f s (Metric.ball xStar r)) xStar‖ ≤ lam ∧
      lam ≤ (1 / 2 : ℝ) * hessianDiagNorm (genNewtonStep f s (Metric.ball xStar r)) xStar := by
  obtain ⟨hfix, hJ⟩ := jacobianMatrix_genNewtonStep_eq_zero h
  rw [genNewtonSeq_eq_fixedPointSeq] at hlam
  exact half_norm_muDiag_le_and_le_half_hessianDiagNorm hg hfix hJ hlam
end GenNewtonLambdaBounds

/-! ### 5. Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section StrictBoundsWitness
private noncomputable def quadFormFin2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * x.ofLp 0 ^ 2 + b * x.ofLp 1 ^ 2
private lemma hasFDerivAt_quadFormFin2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadFormFin2 a b)
      ((2 * a * x.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * b * x.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
  let p₀ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let p₁ := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  exact (((p₀.hasFDerivAt.pow 2).const_mul a).congr_fderiv (by ext v; simp [p₀]; ring)).add
    (((p₁.hasFDerivAt.pow 2).const_mul b).congr_fderiv (by ext v; simp [p₁]; ring))
private lemma hessianMatrix_quadFormFin2_zero (a b : ℝ) :
    Optimization.hessianMatrix (quadFormFin2 a b) 0 = Matrix.diagonal ![2 * a, 2 * b] := by
  let p₀ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let p₁ := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    p₀.smulRight ((2 * a) • p₀) + p₁.smulRight ((2 * b) • p₁)
  have hfderiv_eq : fderiv ℝ (quadFormFin2 a b) = L := by
    funext x; rw [(hasFDerivAt_quadFormFin2 a b x).fderiv]; ext v; simp [L, p₀, p₁]; ring
  ext i j; rw [Optimization.hessianMatrix_apply, hfderiv_eq, L.fderiv]
  fin_cases i <;> fin_cases j <;> simp [L, p₀, p₁, EuclideanSpace.single]
private lemma diag_fin2_symmMu_and_norm {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    symmMu (Matrix.isSymm_diagonal ![c, d]) = c ∧ ‖Matrix.diagonal ![c, d]‖ = d := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c, d]
  have hS : M.IsSymm := Matrix.isSymm_diagonal ![c, d]
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have htr : M.trace = c + d := by simp [M, Matrix.trace, Fin.sum_univ_two]
  have hdet : M.det = c * d := by simp [M]
  have hdisc : Real.sqrt (M.trace ^ 2 - 4 * M.det) = d - c := by
    rw [show M.trace ^ 2 - 4 * M.det = (d - c) ^ 2 by rw [htr, hdet]; ring,
      Real.sqrt_sq (sub_nonneg.mpr hcd)]
  have hmin := hH.minEigenvalue_fin_two; have hmax := hH.maxEigenvalue_fin_two
  simp only [RCLike.re_to_real] at hmin hmax
  have heig : symmMinEigenvalue hS = c ∧ symmMaxEigenvalue hS = d := by
    rw [symmMinEigenvalue_def, symmMaxEigenvalue_def]; change hH.minEigenvalue = c ∧ _
    rw [hmin, hmax, hdisc, htr]; constructor <;> ring
  refine ⟨by rw [symmMu_of_min_nonneg hS (heig.1.symm ▸ hc), heig.1], ?_⟩
  rw [norm_eq_symmSpectralRadius hS, symmSpectralRadius_def, heig.1, heig.2,
    abs_of_nonneg hc, abs_of_nonneg (hc.trans hcd), max_eq_right hcd]
private noncomputable def strictWitnessMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  quadFormFin2 1 3 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    quadFormFin2 2 2 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Genuine two-dimensional quadratic fixed-point iteration
`g(x₀, x₁) = (x₀² + 3 x₁², 2 x₀² + 2 x₁²)` with `x₀ = (1/8, 1/8)` and `xStar = 0`, exhibiting all
hypotheses and strict inequalities `0 < (1 / 2) * ‖μ(0)‖ < 2 √2 < (1 / 2) * ‖T_g(0)‖`. -/
theorem exists_strict_lambdaBounds_fin2 :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 g ∧ g 0 = 0 ∧ jacobianMatrix g 0 = 0 ∧
        ConvergesQuadraticallyWith (fixedPointSeq g x₀) 0 (2 * Real.sqrt 2) ∧
        0 < (1 / 2 : ℝ) * ‖muDiag g 0‖ ∧ (1 / 2 : ℝ) * ‖muDiag g 0‖ < 2 * Real.sqrt 2 ∧
        2 * Real.sqrt 2 < (1 / 2 : ℝ) * hessianDiagNorm g 0 := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let diagVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • (e₀ + e₁)
  let x₀ := diagVec (1 / 8); let a : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k)
  have hdiag_ofLp : ∀ t : ℝ, (diagVec t).ofLp 0 = t ∧ (diagVec t).ofLp 1 = t := fun t ↦ by
    simp [diagVec, e₀, e₁, EuclideanSpace.single]
  have hdiag_norm : ∀ {t : ℝ}, 0 ≤ t → ‖diagVec t‖ = Real.sqrt 2 * t := fun {t} ht ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, (hdiag_ofLp t).1, (hdiag_ofLp t).2,
      Real.norm_of_nonneg ht, show t ^ 2 + t ^ 2 = 2 * t ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq ht]
  have hcont_q : ∀ c d : ℝ, ContDiff ℝ 2 (quadFormFin2 c d) := fun c d ↦
    (contDiff_const.mul
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)).add
      (contDiff_const.mul
        (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2))
  have hg_c2 : ContDiff ℝ 2 strictWitnessMap :=
    ((hcont_q 1 3).smul contDiff_const).add ((hcont_q 2 2).smul contDiff_const)
  have hcoord0 : coordFun strictWitnessMap 0 = quadFormFin2 1 3 := by
    funext x; simp [coordFun_apply, strictWitnessMap, EuclideanSpace.single]
  have hcoord1 : coordFun strictWitnessMap 1 = quadFormFin2 2 2 := by
    funext x; simp [coordFun_apply, strictWitnessMap, EuclideanSpace.single]
  have hg0 : strictWitnessMap 0 = 0 := by
    ext i; fin_cases i <;> simp [strictWitnessMap, quadFormFin2, EuclideanSpace.single]
  have hJ0 : jacobianMatrix strictWitnessMap 0 = 0 := by
    ext i j; rw [jacobianMatrix_apply, Matrix.zero_apply]; fin_cases i
    · simp only [Fin.zero_eta]; rw [hcoord0, (hasFDerivAt_quadFormFin2 1 3 0).fderiv]; simp
    · simp only [Fin.mk_one]; rw [hcoord1, (hasFDerivAt_quadFormFin2 2 2 0).fderiv]; simp
  have hH0 : coordHessian strictWitnessMap 0 0 = Matrix.diagonal ![2, 6] := by
    rw [coordHessian_def, hcoord0, hessianMatrix_quadFormFin2_zero 1 3]; norm_num
  have hH1 : coordHessian strictWitnessMap 1 0 = Matrix.diagonal ![4, 4] := by
    rw [coordHessian_def, hcoord1, hessianMatrix_quadFormFin2_zero 2 2]; norm_num
  have hd26 := diag_fin2_symmMu_and_norm (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 6)
  have hd44 := diag_fin2_symmMu_and_norm (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 4)
  have hmu_norm : (1 / 2 : ℝ) * ‖muDiag strictWitnessMap 0‖ = Real.sqrt 5 := by
    have hmu0 : (muDiag strictWitnessMap 0).ofLp 0 = 2 := by
      rw [muDiag_apply_of_contDiffAt (hg_c2.contDiffAt (x := 0)), ← hd26.1]; congr!
    have hmu1 : (muDiag strictWitnessMap 0).ofLp 1 = 4 := by
      rw [muDiag_apply_of_contDiffAt (hg_c2.contDiffAt (x := 0)), ← hd44.1]; congr!
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hmu0, hmu1,
      show ‖(2 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2 = 20 by norm_num,
      ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hhess_norm : (1 / 2 : ℝ) * hessianDiagNorm strictWitnessMap 0 = Real.sqrt 13 := by
    rw [hessianDiagNorm_def, hessianTupleNorm_def, Fin.sum_univ_two, hH0, hH1, hd26.2, hd44.2,
      show (6 : ℝ) ^ 2 + 4 ^ 2 = 52 by norm_num, ← sq_eq_sq₀ (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hg_diag : ∀ t : ℝ, strictWitnessMap (diagVec t) = diagVec (4 * t ^ 2) := fun t ↦ by
    ext i; fin_cases i <;>
      simp [strictWitnessMap, quadFormFin2, diagVec, e₀, e₁, EuclideanSpace.single] <;> ring
  have ha_rec : ∀ k, a (k + 1) = 4 * a k ^ 2 := fun k ↦ by
    dsimp only [a]; rw [pow_succ, pow_mul]; ring
  have hseq_eq : ∀ k, fixedPointSeq strictWitnessMap x₀ k = diagVec (a k) := fun k ↦ by
    induction k with
    | zero => rw [fixedPointSeq_zero]; dsimp only [x₀]; congr 1; norm_num [a]
    | succ k ih => rw [fixedPointSeq_succ, ih, hg_diag, ha_rec]
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  have hconv : ConvergesQuadraticallyWith (fixedPointSeq strictWitnessMap x₀) 0
      (2 * Real.sqrt 2) := by
    rw [convergesQuadraticallyWith_iff]; refine ⟨?_, fun k hzero ↦ ?_, by positivity, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa only [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (Real.sqrt 2 * (1 / 4))))
      rw [sub_zero, hseq_eq k, hdiag_norm (ha_pos k).le]
      have hpow_le : (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) k.lt_two_pow_self.le
      dsimp only [a]; nlinarith [Real.sqrt_nonneg 2]
    · have h0 : (fixedPointSeq strictWitnessMap x₀ k).ofLp 0 = 0 := by rw [hzero]; rfl
      rw [hseq_eq k, (hdiag_ofLp _).1] at h0; exact (ha_pos k).ne' h0
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hak : a k ≠ 0 := (ha_pos k).ne'
      rw [sub_zero, sub_zero, hseq_eq (k + 1), hseq_eq k, hdiag_norm (ha_pos (k + 1)).le,
        hdiag_norm (ha_pos k).le, mul_pow (Real.sqrt 2) (a k) 2, Real.sq_sqrt (by norm_num),
        ha_rec k]; field_simp [hak]; ring
  have hsqrt8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨strictWitnessMap, x₀, hg_c2, hg0, hJ0, hconv,
    by rw [hmu_norm]; exact Real.sqrt_pos.mpr (by norm_num),
    by rw [hmu_norm, hsqrt8]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    by rw [hhess_norm, hsqrt8]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
end StrictBoundsWitness

end Papers.arxiv_2103_14774
