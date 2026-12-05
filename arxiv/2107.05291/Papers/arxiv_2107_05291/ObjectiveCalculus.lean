module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2107_05291.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Calculus, Convexity, and Semi-Dual Equivalence for `H_ε`

First- and second-order differential calculus, uniform bounds, Hessian spectrum and rank,
coercivity, unique minimization on `⟨v_J⟩ᗮ`, and semi-dual equivalence for the regularized
semi-discrete optimal transport objective `H_ε` in *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`).

## Main declarations

* `Papers.arxiv_2107_05291.hasGradientAt_hEps`, `hasFDerivAt_gibbsWeight`,
  `hasFDerivAt_gradhEps`, `convexOn_univ_hEps`.
* `Papers.arxiv_2107_05291.norm_gibbsWeight_le_one`, `norm_gradhEps_le`, `norm_gradHEps_le`,
  `hesshEps_isHermitian`, `hesshEps_posSemidef`, `eigMax_hesshEps_le`, `opNorm_hesshEps_le`,
  `hesshEps_mulVec_vJ`, `hesshEps_pos_on_vJOrth`, `orthLambdaMin_hesshEps_pos`, `rank_hesshEps`.
* `Papers.arxiv_2107_05291.integrable_cost_of_le_add`, `integrable_hEps`,
  `integrable_gradhEps`, `integrable_hesshEps`, `hasGradientAt_HEps`, `hasFDerivAt_gradHEps`,
  `convexOn_univ_HEps`, `hessHEps_isHermitian`, `hessHEps_posSemidef`, `eigMax_hessHEps_le`,
  `hessHEps_mulVec_vJ`, `hessHEps_pos_on_vJOrth`, `orthLambdaMin_hessHEps_pos`, `rank_hessHEps`,
  `hessHEps_eq_at_minimizer`.
* `Papers.arxiv_2107_05291.HEps_shift`, `HEps_projJ`, `strictConvexOn_HEps_vJOrth`,
  `HEps_linear_coercive_vJOrth`, `isMinOn_univ_of_isMinOn_vJOrth`,
  `gradHEps_eq_zero_of_isMinOn`, `isMinOn_univ_of_gradHEps_eq_zero`,
  `existsUnique_minimizer_HEps_vJOrth`, `HEps_sub_min_le`,
  `primalOTCost_eq_neg_HEps_minimizer`.

## Source correspondence

* Section 2.1 (`\eqref{Condcost}`, `\eqref{Semi-dualdisc}`): `integrable_cost_of_le_add`,
  `primalOTCost_eq_neg_HEps_minimizer`.
* Section 4.1 (`\eqref{Grad.h}`, `\eqref{Hessian.h}`, `\eqref{Grad.H}`, `\eqref{Hessian.H}`,
  `\eqref{eq:Hess_vast}`): `hasGradientAt_hEps`, `hasFDerivAt_gibbsWeight`,
  `hasFDerivAt_gradhEps`, `hasGradientAt_HEps`, `hasFDerivAt_gradHEps`, `hessHEps_eq_at_minimizer`.
* Section 4.2 (`\eqref{eq:boundgradient}`, `\eqref{eq:boundHepsgradient}`,
  `\eqref{eq:boundlambdamax}`): `norm_gradhEps_le`, `norm_gradHEps_le`, `eigMax_hesshEps_le`,
  `eigMax_hessHEps_le`, `hesshEps_posSemidef`, `hessHEps_posSemidef`, `hesshEps_mulVec_vJ`,
  `hessHEps_mulVec_vJ`, `hesshEps_pos_on_vJOrth`, `hessHEps_pos_on_vJOrth`, `rank_hesshEps`,
  `rank_hessHEps`, `HEps_shift`, `strictConvexOn_HEps_vJOrth`, `HEps_linear_coercive_vJOrth`,
  `existsUnique_minimizer_HEps_vJOrth`.
* Section 4.3 (`\eqref{TAYLOR1}`): `HEps_sub_min_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. First and Second Derivatives and Convexity of `hEps` -/

section PointwiseCalculus

private lemma fin_pos_of_sum_eq_one {J : ℕ} {ν : Fin J → ℝ} (hν_sum : ∑ j, ν j = 1) : 0 < J := by
  by_contra h0
  have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
  simp at hν_sum

private lemma sum_nu_exp_pos {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    0 < ∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε) :=
  Finset.sum_pos (fun j _ ↦ mul_pos (hν j) (Real.exp_pos _)) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩

private lemma hasFDerivAt_nu_exp {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ ν j * Real.exp ((u.ofLp j - c x j) / ε))
      ((ν j * Real.exp ((v.ofLp j - c x j) / ε) * ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j) v := by
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ (u.ofLp j - c x j) / ε)
      (ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j) v := by
    have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ u.ofLp j - c x j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (c x j)
    have h1 := h0.const_mul ε⁻¹
    rw [show (fun u : EuclideanSpace ℝ (Fin J) ↦ (u.ofLp j - c x j) / ε) =
        fun u ↦ ε⁻¹ * ((EuclideanSpace.proj (𝕜 := ℝ) j) u - c x j) from
      funext fun u ↦ by simp [div_eq_inv_mul]]
    exact h1
  have hexp := ((Real.hasDerivAt_exp _).comp_hasFDerivAt v hlin).const_mul (ν j)
  refine hexp.congr_fderiv ?_
  ext w; simp [smul_eq_mul, mul_assoc]

private lemma hesshEps_toEuclideanLin_apply {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v w : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    ((hesshEps c ε ν x v).toEuclideanLin w).ofLp j =
      ε⁻¹ * ((gibbsWeight c ε ν x v).ofLp j *
        (w.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * w.ofLp k)) := by
  rw [hesshEps_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hjk : ∑ k : Fin J,
      (gibbsWeight c ε ν x v).ofLp j * (gibbsWeight c ε ν x v).ofLp k * w.ofLp k =
      (gibbsWeight c ε ν x v).ofLp j *
        ∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * w.ofLp k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hjk]; ring

/-- Gradient of `h_ε(x, v)` with respect to `v`: `∇_v h_ε(x, v) = π(x, v) - ν`. -/
theorem hasGradientAt_hEps {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    HasGradientAt (hEps c ε ν x) (gradhEps c ε ν x v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hSpos := sum_nu_exp_pos hJ c ε hν x v
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦
      ∑ j : Fin J, ν j * Real.exp ((u.ofLp j - c x j) / ε))
      (∑ j : Fin J,
        (ν j * Real.exp ((v.ofLp j - c x j) / ε) * ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j) v :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_nu_exp c ν x v j
  have hlog := (Real.hasDerivAt_log hSpos.ne').comp_hasFDerivAt v hsum
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ ∑ j : Fin J, u.ofLp j * ν j)
      (∑ j : Fin J, ν j • EuclideanSpace.proj (𝕜 := ℝ) j) v :=
    HasFDerivAt.fun_sum fun j _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.mul_const (ν j)).congr_fderiv
        (by ext w; simp [smul_eq_mul]))
  have htot : HasFDerivAt (hEps c ε ν x)
      ((ε • ((∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε))⁻¹ •
        ∑ j : Fin J,
          (ν j * Real.exp ((v.ofLp j - c x j) / ε) * ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j)) -
        ∑ j : Fin J, ν j • EuclideanSpace.proj (𝕜 := ℝ) j) v :=
    ((hlog.const_mul ε).const_add ε).sub hlin
  refine htot.congr_fderiv ?_
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, gibbsWeight_apply,
    sub_apply, smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hS := hSpos.ne'
  field_simp [hε, hS]

/-- Fréchet derivative of the Gibbs weight map `v ↦ π(x, v)` with respect to `v`. -/
theorem hasFDerivAt_gibbsWeight {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (gibbsWeight c ε ν x)
      ((hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap) v := by
  have hSpos := sum_nu_exp_pos hJ c ε hν x v
  have hS := hSpos.ne'
  let Sfn : EuclideanSpace ℝ (Fin J) → ℝ :=
    fun u ↦ ∑ k : Fin J, ν k * Real.exp ((u.ofLp k - c x k) / ε)
  let S' : StrongDual ℝ (EuclideanSpace ℝ (Fin J)) :=
    ∑ k : Fin J,
      (ν k * Real.exp ((v.ofLp k - c x k) / ε) * ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) k
  have hS_deriv : HasFDerivAt Sfn S' v :=
    HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_nu_exp c (ε := ε) ν x v k
  let D : Fin J → StrongDual ℝ (EuclideanSpace ℝ (Fin J)) := fun j ↦
    ((Sfn v) ^ 2)⁻¹ •
      (Sfn v • ((ν j * Real.exp ((v.ofLp j - c x j) / ε) * ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j) -
        (ν j * Real.exp ((v.ofLp j - c x j) / ε)) • S')
  have hcoord : ∀ j : Fin J,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ (gibbsWeight c ε ν x u).ofLp j) (D j) v :=
    fun j ↦ by
      have hinv : HasFDerivAt (fun u ↦ (Sfn u)⁻¹) (-(Sfn v ^ 2)⁻¹ • S') v :=
        (hasDerivAt_inv hS).comp_hasFDerivAt v hS_deriv
      have hprod := (hasFDerivAt_nu_exp c (ε := ε) ν x v j).mul hinv
      have hdiv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin J) ↦ (gibbsWeight c ε ν x u).ofLp j)
          ((ν j * Real.exp ((v.ofLp j - c x j) / ε)) • -(Sfn v ^ 2)⁻¹ • S' +
            (Sfn v)⁻¹ • (ν j * Real.exp ((v.ofLp j - c x j) / ε) * ε⁻¹) •
              EuclideanSpace.proj (𝕜 := ℝ) j) v :=
        hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp [gibbsWeight_apply, Sfn, div_eq_mul_inv])
      refine hdiv.congr_fderiv ?_
      ext w
      simp only [D, Sfn, add_apply, smul_apply, sub_apply, smul_eq_mul,
        EuclideanSpace.coe_proj]
      field_simp [hS]; ring
  have hpi := ((EuclideanSpace.equiv (Fin J) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp v
    (hasFDerivAt_pi.mpr hcoord)
  have hpi' : HasFDerivAt (gibbsWeight c ε ν x)
      ((EuclideanSpace.equiv (Fin J) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi D)) v :=
    hpi.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ext j; rfl)
  refine hpi'.congr_fderiv ?_
  ext w j
  have hLHS :
      (((EuclideanSpace.equiv (Fin J) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi D)) w).ofLp j = D j w := by
    change ((EuclideanSpace.equiv (Fin J) ℝ).symm (ContinuousLinearMap.pi D w)).ofLp j = D j w
    simp
  rw [hLHS]
  simp only [LinearMap.coe_toContinuousLinearMap', hesshEps_toEuclideanLin_apply,
    gibbsWeight_apply, D, S', Sfn, smul_apply, sub_apply, sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  have hsum1 : ∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε) /
      (∑ i : Fin J, ν i * Real.exp ((v.ofLp i - c x i) / ε)) * w.ofLp k =
      (∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε) * w.ofLp k) /
      ∑ i : Fin J, ν i * Real.exp ((v.ofLp i - c x i) / ε) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum2 : ∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε) * ε⁻¹ * w.ofLp k =
      ε⁻¹ * ∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε) * w.ofLp k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum1, hsum2]
  field_simp [hε, hS]

/-- Fréchet derivative (Hessian) of `v ↦ ∇_v h_ε(x, v)` with respect to `v`. -/
theorem hasFDerivAt_gradhEps {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (gradhEps c ε ν x)
      ((hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap) v := by
  have hfun : (fun u ↦ gibbsWeight c ε ν x u - WithLp.toLp 2 ν) = gradhEps c ε ν x := by
    ext u j; rw [gradhEps_def]
  rw [← hfun]
  exact (hasFDerivAt_gibbsWeight hJ c hε hν x v).sub_const (WithLp.toLp 2 ν)

/-- Global convexity of `v ↦ h_ε(x, v)` on `EuclideanSpace ℝ (Fin J)`. -/
theorem convexOn_univ_hEps {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) :
    ConvexOn ℝ Set.univ (hEps c ε ν x) := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hlse : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin J) ↦
      Finset.univ.logSumExp (fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j))) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hpt : (fun j : Fin J ↦ ((a • u + b • v).ofLp j - c x j) / ε + Real.log (ν j)) =
        a • (fun j ↦ (u.ofLp j - c x j) / ε + Real.log (ν j)) +
        b • (fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j)) := by
      ext j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (a * u.ofLp j + b * v.ofLp j - c x j) / ε + Real.log (ν j)
          = (a * u.ofLp j + b * v.ofLp j - (a + b) * c x j) / ε + (a + b) * Real.log (ν j) := by
            rw [hab, one_mul, one_mul]
        _ = _ := by ring
    dsimp only
    rw [hpt]
    exact (Finset.convexOn_univ_logSumExp hne).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have haff : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin J) ↦
      ε - ∑ j : Fin J, v.ofLp j * ν j) := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin J, (a * u.ofLp j + b * v.ofLp j) * ν j =
        a * (∑ j : Fin J, u.ofLp j * ν j) + b * (∑ j : Fin J, v.ofLp j * ν j) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum]; nlinarith
  convert (hlse.smul hε).add haff using 1
  ext v; rw [hEps_eq_logSumExp c ε hν]; simp [smul_eq_mul]; ring

end PointwiseCalculus

/-! ### 2. Uniform Bounds, Hessian Positivity, Kernel, and Rank of `hesshEps` -/

section UniformBoundsAndHessian

private lemma norm_le_one_of_nonneg_sum_eq_one {J : ℕ} (p : EuclideanSpace ℝ (Fin J))
    (hp0 : ∀ j, 0 ≤ p.ofLp j) (hp1 : ∑ j : Fin J, p.ofLp j = 1) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin J, ‖p.ofLp j‖ ^ 2
        = ∑ j : Fin J, (p.ofLp j) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ j : Fin J, p.ofLp j := Finset.sum_le_sum fun j _ ↦ by
          have hj1 : p.ofLp j ≤ 1 :=
            hp1 ▸ Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)
          nlinarith [hp0 j]
      _ = 1 := hp1
  exact ((sq_le_one_iff_abs_le_one ‖p‖).mp hsq).trans' (le_abs_self _)

/-- The Gibbs weight vector `π(x, v)` has Euclidean norm at most `1`. -/
theorem norm_gibbsWeight_le_one {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    ‖gibbsWeight c ε ν x v‖ ≤ 1 :=
  norm_le_one_of_nonneg_sum_eq_one _
    (fun j ↦ (gibbsWeight_pos c ε hJ hν x v j).le) (gibbsWeight_sum_eq_one c ε hJ hν x v)

/-- Uniform gradient bound `‖∇_v h_ε(x, v)‖ ≤ 2`. -/
theorem norm_gradhEps_le {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    ‖gradhEps c ε ν x v‖ ≤ 2 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  rw [gradhEps_def]
  have h1 := norm_gibbsWeight_le_one hJ c ε hν x v
  have h2 : ‖WithLp.toLp 2 ν‖ ≤ 1 :=
    norm_le_one_of_nonneg_sum_eq_one _ (fun j ↦ (hν j).le) hν_sum
  linarith [norm_sub_le (gibbsWeight c ε ν x v) (WithLp.toLp 2 ν)]

/-- Uniform gradient bound `‖∇ H_ε(v)‖ ≤ 2` for any probability measure `μ`. -/
theorem norm_gradHEps_le {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (v : EuclideanSpace ℝ (Fin J)) :
    ‖gradHEps c ε μ ν v‖ ≤ 2 := by
  rw [gradHEps_def]
  simpa using MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (C := 2)
    (ae_of_all _ fun x ↦ norm_gradhEps_le c ε hν hν_sum x v)

/-- Symmetry of the pointwise Hessian `∇²_v h_ε(x, v)`. -/
theorem hesshEps_isHermitian {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    (hesshEps c ε ν x v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, mul_comm]

private lemma hesshEps_quad_eq {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v w : EuclideanSpace ℝ (Fin J)) :
    let p := (gibbsWeight c ε ν x v).ofLp
    let m := ∑ k : Fin J, p k * w.ofLp k
    ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ = ε⁻¹ * ∑ j : Fin J, p j * (w.ofLp j - m) ^ 2 ∧
    ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ =
      ε⁻¹ * (∑ j : Fin J, p j * (w.ofLp j) ^ 2 - m ^ 2) := by
  intro p m
  have hp1 := gibbsWeight_sum_eq_one c ε hJ hν x v
  have hinner : ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ =
      ε⁻¹ * (∑ j : Fin J, p j * (w.ofLp j) ^ 2 - m ^ 2) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hesshEps_toEuclideanLin_apply]
    calc ∑ j : Fin J, (ε⁻¹ * (p j * (w.ofLp j - m))) * w.ofLp j
        = ε⁻¹ * ∑ j : Fin J, (p j * (w.ofLp j) ^ 2 - (p j * w.ofLp j) * m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ε⁻¹ * (∑ j : Fin J, p j * (w.ofLp j) ^ 2 - m ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; simp [m, sq]
  have hvar : ∑ j : Fin J, p j * (w.ofLp j - m) ^ 2 =
      ∑ j : Fin J, p j * (w.ofLp j) ^ 2 - m ^ 2 := by
    calc ∑ j : Fin J, p j * (w.ofLp j - m) ^ 2
        = ∑ j : Fin J, (p j * (w.ofLp j) ^ 2 - 2 * m * (p j * w.ofLp j) + m ^ 2 * p j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin J, p j * (w.ofLp j) ^ 2 - 2 * m * (∑ j : Fin J, p j * w.ofLp j) +
            m ^ 2 * (∑ j : Fin J, p j) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hp1]; dsimp [m]; ring
  exact ⟨hinner.trans (congrArg (ε⁻¹ * ·) hvar.symm), hinner⟩

/-- Positive semidefiniteness of `∇²_v h_ε(x, v)`. -/
theorem hesshEps_posSemidef {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    (hesshEps c ε ν x v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hesshEps_isHermitian c ε ν x v) fun u ↦ ?_
  let w : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 u
  have hinner : star u ⬝ᵥ (hesshEps c ε ν x v).mulVec u =
      ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ := by
    simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner, (hesshEps_quad_eq hJ c ε hν x v w).1]
  exact mul_nonneg (inv_nonneg.mpr hε) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (gibbsWeight_pos c ε hJ hν x v j).le (sq_nonneg _))

/-- Largest eigenvalue bound `λ_max(∇²_v h_ε(x, v)) ≤ ε⁻¹`. -/
theorem eigMax_hesshEps_le {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    eigMax (hesshEps c ε ν x v) ≤ ε⁻¹ := by
  refine eigMax_le_of_forall hJ _ fun w ↦ ?_
  rw [(hesshEps_quad_eq hJ c ε hν x v w).2]
  have hle : ∑ j : Fin J, (gibbsWeight c ε ν x v).ofLp j * (w.ofLp j) ^ 2 -
      (∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * w.ofLp k) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ j : Fin J, (gibbsWeight c ε ν x v).ofLp j * (w.ofLp j) ^ 2 ≤
        ∑ j : Fin J, ‖w.ofLp j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (gibbsWeight_le_one c ε hν x v j)
    linarith [sq_nonneg (∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * w.ofLp k)]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε)

/-- Operator norm bound `‖∇²_v h_ε(x, v)‖_op ≤ ε⁻¹`. -/
theorem opNorm_hesshEps_le {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    ‖(hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap‖ ≤ ε⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hε) fun w ↦ ?_
  let p := (gibbsWeight c ε ν x v).ofLp
  let m := ∑ k : Fin J, p k * w.ofLp k
  have hsq : ‖(hesshEps c ε ν x v).toEuclideanLin w‖ ^ 2 ≤ (ε⁻¹ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin J, ‖((hesshEps c ε ν x v).toEuclideanLin w).ofLp j‖ ^ 2
        = (ε⁻¹) ^ 2 * ∑ j : Fin J, (p j) ^ 2 * (w.ofLp j - m) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hesshEps_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]; ring
      _ ≤ (ε⁻¹) ^ 2 * ∑ j : Fin J, p j * (w.ofLp j - m) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            have hp0 := (gibbsWeight_pos c ε hJ hν x v j).le
            have hp1 := gibbsWeight_le_one c ε hν x v j
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) (sq_nonneg _)
      _ = ε⁻¹ * ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ := by
          rw [(hesshEps_quad_eq hJ c ε hν x v w).1]; ring
      _ ≤ ε⁻¹ * (eigMax (hesshEps c ε ν x v) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (rayleigh_le_eigMax _ w) (inv_nonneg.mpr hε)
      _ ≤ ε⁻¹ * (ε⁻¹ * ‖w‖ ^ 2) := by
          have := eigMax_hesshEps_le hJ c hε hν x v
          have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε
          gcongr
      _ = (ε⁻¹ * ‖w‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (inv_nonneg.mpr hε) (norm_nonneg w))).2

/-- The canonical unit vector `v_J` lies in the kernel of `∇²_v h_ε(x, v)`. -/
theorem hesshEps_mulVec_vJ {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    (hesshEps c ε ν x v).mulVec (vJ J).ofLp = 0 := by
  ext i
  have h := hesshEps_toEuclideanLin_apply c ε ν x v (vJ J) i
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp] at h
  simp only [vJ_ofLp_apply] at h
  rw [← Finset.sum_mul, gibbsWeight_sum_eq_one c ε hJ hν x v, one_mul, sub_self, mul_zero,
    mul_zero] at h
  simpa using h

private lemma hesshEps_pos_on_vJOrth_aux {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) {w : EuclideanSpace ℝ (Fin J)} (hw : w ∈ vJOrth J)
    (hw0 : w ≠ 0) :
    0 < ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ := by
  rw [(hesshEps_quad_eq hJ c ε hν x v w).1]
  refine mul_pos (inv_pos.mpr hε) ?_
  let p := (gibbsWeight c ε ν x v).ofLp
  let m := ∑ k : Fin J, p k * w.ofLp k
  have hnn : ∀ j : Fin J, 0 ≤ p j * (w.ofLp j - m) ^ 2 :=
    fun j ↦ mul_nonneg (gibbsWeight_pos c ε hJ hν x v j).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn j) fun hzero ↦ hw0 ?_
  have hterm : ∀ j : Fin J, w.ofLp j = m := fun j ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hzero.symm j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left
      (gibbsWeight_pos c ε hJ hν x v j).ne'))
  have hm0 : m = 0 := by
    have hJm : (J : ℝ) * m = 0 := by
      simpa [hterm, Finset.sum_const, nsmul_eq_mul] using (mem_vJOrth_iff hJ w).mp hw
    exact (mul_eq_zero.mp hJm).resolve_left (Nat.cast_ne_zero.mpr hJ.ne')
  ext j; simpa [hm0] using hterm j

/-- Strict positive definiteness of `∇²_v h_ε(x, v)` restricted to `⟨v_J⟩ᗮ`. -/
theorem hesshEps_pos_on_vJOrth {X : Type*} {J : ℕ} (hJ : 2 ≤ J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) {w : EuclideanSpace ℝ (Fin J)} (hw : w ∈ vJOrth J)
    (hw0 : w ≠ 0) :
    0 < ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ :=
  hesshEps_pos_on_vJOrth_aux (by omega) c hε hν x v hw hw0

/-- Strict positivity of `orthLambdaMin (∇²_v h_ε(x, v))` when `2 ≤ J`. -/
theorem orthLambdaMin_hesshEps_pos {X : Type*} {J : ℕ} (hJ : 2 ≤ J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    0 < orthLambdaMin (hesshEps c ε ν x v) :=
  (orthLambdaMin_pos_iff hJ _).mpr fun _ hw hw0 ↦ hesshEps_pos_on_vJOrth hJ c hε hν x v hw hw0

private lemma rank_eq_sub_one_of_mulVec_vJ_of_pos_on_vJOrth {J : ℕ} (hJ : 1 ≤ J)
    {A : Matrix (Fin J) (Fin J) ℝ} (hvJ : A.mulVec (vJ J).ofLp = 0)
    (hpos : ∀ w ∈ vJOrth J, w ≠ 0 → 0 < ⟪w, A.toEuclideanLin w⟫_ℝ) :
    A.rank = J - 1 := by
  have hJpos : 0 < J := hJ
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hAvJ : A.toEuclideanLin (vJ J) = 0 := by
    ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hvJ i
  have hker : LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {vJ J} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro u hu
      have hdecomp : u = (projJ J).toEuclideanLin u + ⟪vJ J, u⟫_ℝ • vJ J := by
        rw [projJ_mulVec]; abel
      have hAu : A.toEuclideanLin ((projJ J).toEuclideanLin u) = 0 := by
        have hlin : A.toEuclideanLin u =
            A.toEuclideanLin ((projJ J).toEuclideanLin u) +
              ⟪vJ J, u⟫_ℝ • A.toEuclideanLin (vJ J) := by
          nth_rw 1 [hdecomp]; simp [map_add, map_smul]
        rw [LinearMap.mem_ker.mp hu, hAvJ, smul_zero, add_zero] at hlin; exact hlin.symm
      have horth0 : (projJ J).toEuclideanLin u = 0 := by
        by_contra hne
        have hlt := hpos _ (projJ_mem_vJOrth hJpos u) hne
        rw [hAu, inner_zero_right] at hlt; exact lt_irrefl 0 hlt
      rw [hdecomp, horth0, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · intro u hu; rcases Set.mem_singleton_iff.mp hu with rfl; exact LinearMap.mem_ker.mpr hAvJ
  have hdim := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  have hspan : Module.finrank ℝ (Submodule.span ℝ {vJ J}) = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have hv := norm_vJ hJpos; rw [h0, norm_zero] at hv; norm_num at hv
  rw [hker, hspan, finrank_euclideanSpace_fin] at hdim; omega

/-- The pointwise Hessian `∇²_v h_ε(x, v)` has rank `J - 1`. -/
theorem rank_hesshEps {X : Type*} {J : ℕ} (hJ : 1 ≤ J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) :
    (hesshEps c ε ν x v).rank = J - 1 :=
  rank_eq_sub_one_of_mulVec_vJ_of_pos_on_vJOrth hJ (hesshEps_mulVec_vJ hJ c ε hν x v)
    fun _ hw hw0 ↦ hesshEps_pos_on_vJOrth_aux hJ c hε hν x v hw hw0

end UniformBoundsAndHessian

/-! ### 3. Integrability, Gradients, and Hessians of `H_ε` -/

section PopulationCalculus

/-- Derives coordinatewise cost integrability from `0 ≤ c x j ≤ c_X x + c_Y j`. -/
theorem integrable_cost_of_le_add {X : Type*} [MeasurableSpace X] {J : ℕ} {μ : Measure X}
    [IsFiniteMeasure μ] {c : X → Fin J → ℝ} {cX : X → ℝ} (cY : Fin J → ℝ)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (hc_nonneg : ∀ x j, 0 ≤ c x j) (hc_le : ∀ x j, c x j ≤ cX x + cY j)
    (hcX : Integrable cX μ) (j : Fin J) :
    Integrable (fun x ↦ c x j) μ :=
  (hcX.add (integrable_const (cY j))).mono' (hc_meas j)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hc_nonneg x j)]; exact hc_le x j)

private lemma aemeasurable_gibbsWeight_coord {X : Type*} [MeasurableSpace X] {J : ℕ}
    {μ : Measure X} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (v : EuclideanSpace ℝ (Fin J))
    (j : Fin J) :
    AEMeasurable (fun x ↦ (gibbsWeight c ε ν x v).ofLp j) μ := by
  have hterm : ∀ k : Fin J,
      AEMeasurable (fun x ↦ ν k * Real.exp ((v.ofLp k - c x k) / ε)) μ := fun k ↦
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((aemeasurable_const.sub (hc_meas k).aemeasurable).div_const ε)).const_mul (ν k)
  simp_rw [gibbsWeight_apply]
  exact (hterm j).div (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hterm k)

private lemma aestronglyMeasurable_gibbsWeight {X : Type*} [MeasurableSpace X] {J : ℕ}
    {μ : Measure X} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (v : EuclideanSpace ℝ (Fin J)) :
    AEStronglyMeasurable (fun x ↦ gibbsWeight c ε ν x v) μ := by
  have heq : (fun x ↦ gibbsWeight c ε ν x v) =
      fun x ↦ ∑ j : Fin J, (gibbsWeight c ε ν x v).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext x i
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (aemeasurable_gibbsWeight_coord c ε ν hc_meas v j).aestronglyMeasurable.smul_const _

/-- Integrability of `x ↦ h_ε(x, v)` when each cost coordinate `x ↦ c(x, j)` is integrable. -/
theorem integrable_hEps {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    Integrable (fun x ↦ hEps c ε ν x v) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ hEps c ε ν x v) μ := by
    simp_rw [hEps_def]
    exact AEMeasurable.aestronglyMeasurable
      ((aemeasurable_const.add ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (Real.continuous_exp.measurable.comp_aemeasurable
          ((aemeasurable_const.sub (hc_int j).aemeasurable).div_const ε)).const_mul
          (ν j)).log.const_mul ε)).sub aemeasurable_const)
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  let j₀ : Fin J := ⟨0, hJ⟩
  let C₀ : ℝ := ε + ε * Real.log J +
    ε * ∑ j : Fin J, (|v.ofLp j| / ε + |Real.log (ν j)|) + |∑ j : Fin J, v.ofLp j * ν j|
  have hbound_int : Integrable (fun x ↦ C₀ + ∑ j : Fin J, |c x j|) μ :=
    (integrable_const C₀).add (integrable_finsetSum Finset.univ fun j _ ↦ (hc_int j).abs)
  refine hbound_int.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [hEps_eq_logSumExp c ε hν, Real.norm_eq_abs]
  let f : Fin J → ℝ := fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j)
  let g : Fin J → ℝ := fun j ↦ |v.ofLp j| / ε + |Real.log (ν j)| + |c x j| / ε
  have hlog_card : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hJ)
  have hf_le : ∀ j : Fin J, |f j| ≤ g j := fun j ↦ by
    calc |f j| ≤ |(v.ofLp j - c x j) / ε| + |Real.log (ν j)| := abs_add_le _ _
      _ ≤ (|v.ofLp j| + |c x j|) / ε + |Real.log (ν j)| := by
          rw [abs_div, abs_of_pos hε]; gcongr; exact abs_sub _ _
      _ = g j := by simp only [g]; ring
  have hlse_abs : |Finset.univ.logSumExp f| ≤ Real.log J + ∑ j : Fin J, g j := by
    have hj0 := Finset.le_logSumExp f (Finset.mem_univ j₀)
    have hlow : -(∑ j : Fin J, g j) ≤ Finset.univ.logSumExp f := by
      have hle_sum := (hf_le j₀).trans (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_univ j₀))
      linarith [neg_abs_le (f j₀)]
    have hhi : Finset.univ.logSumExp f ≤ Real.log J + ∑ j : Fin J, g j := by
      have hsup := Finset.logSumExp_le_sup'_add_log_card hne f
      have hsup_le : Finset.univ.sup' hne f ≤ ∑ j : Fin J, g j := Finset.sup'_le hne f fun j _ ↦
        (le_abs_self (f j)).trans ((hf_le j).trans (Finset.single_le_sum (fun k _ ↦ by positivity)
          (Finset.mem_univ j)))
      rw [Finset.card_fin] at hsup; linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hmul : ε * ∑ j : Fin J, g j =
      ε * ∑ j : Fin J, (|v.ofLp j| / ε + |Real.log (ν j)|) + ∑ j : Fin J, |c x j| := by
    calc ε * ∑ j : Fin J, g j
        = ∑ j : Fin J, (ε * (|v.ofLp j| / ε + |Real.log (ν j)|) + |c x j|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
            simp only [g]; field_simp [hε.ne']
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  calc |ε + ε * Finset.univ.logSumExp f - ∑ j : Fin J, v.ofLp j * ν j|
      ≤ |ε + ε * Finset.univ.logSumExp f| + |∑ j : Fin J, v.ofLp j * ν j| := abs_sub _ _
    _ ≤ ε + ε * |Finset.univ.logSumExp f| + |∑ j : Fin J, v.ofLp j * ν j| := by
        gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hε, abs_mul, abs_of_pos hε]
    _ ≤ C₀ + ∑ j : Fin J, |c x j| := by nlinarith [hlse_abs, hε]

/-- Integrability of `x ↦ ∇_v h_ε(x, v)`. -/
theorem integrable_gradhEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    Integrable (fun x ↦ gradhEps c ε ν x v) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ gradhEps c ε ν x v) μ := by
    simp_rw [gradhEps_def]
    exact (aestronglyMeasurable_gibbsWeight c ε ν hc_meas v).sub aestronglyMeasurable_const
  exact Integrable.of_bound hmeas 2 (ae_of_all _ fun x ↦ norm_gradhEps_le c ε hν hν_sum x v)

/-- Entrywise integrability of `x ↦ ∇²_v h_ε(x, v) i j`. -/
theorem integrable_hesshEps {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) (i j : Fin J) :
    Integrable (fun x ↦ hesshEps c ε ν x v i j) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ hesshEps c ε ν x v i j) μ := by
    simp_rw [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hi := aemeasurable_gibbsWeight_coord c ε ν hc_meas v i
    have hj := aemeasurable_gibbsWeight_coord c ε ν hc_meas v j
    refine AEMeasurable.aestronglyMeasurable (aemeasurable_const.mul ?_)
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; exact hi.sub (hi.mul hj)
    · simp only [hij, ite_false]; exact aemeasurable_const.sub (hi.mul hj)
  refine Integrable.of_bound hmeas (|ε⁻¹| * 2) (ae_of_all _ fun x ↦ ?_)
  simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi0 := (gibbsWeight_pos c ε hJ hν x v i).le
  have hi1 := gibbsWeight_le_one c ε hν x v i
  have hj0 := (gibbsWeight_pos c ε hJ hν x v j).le
  have hj1 := gibbsWeight_le_one c ε hν x v j
  split_ifs
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hi0, abs_of_nonneg (mul_nonneg hi0 hj0)]; nlinarith
  · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg hi0, abs_of_nonneg hj0]; nlinarith

/-- Gradient of `H_ε`: `∇ H_ε(v) = ∫ ∇_v h_ε(x, v) dμ(x)`. -/
theorem hasGradientAt_HEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    HasGradientAt (HEps c ε μ ν) (gradHEps c ε μ ν v) v := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin J))
  have hgrad_int := integrable_gradhEps c ε μ hν hν_sum hc_meas v
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u x ↦ hEps c ε ν x u)
    (F' := fun u x ↦ L (gradhEps c ε ν x u)) Filter.univ_mem
    (Eventually.of_forall fun u ↦ (integrable_hEps hJ c hε μ hν hc_int u).aestronglyMeasurable)
    (integrable_hEps hJ c hε μ hν hc_int v)
    (L.continuous.comp_aestronglyMeasurable hgrad_int.aestronglyMeasurable)
    (ae_of_all _ fun x u _ ↦ by
      simpa [L, LinearIsometryEquiv.norm_map] using norm_gradhEps_le c ε hν hν_sum x u)
    (integrable_const (2 : ℝ))
    (ae_of_all _ fun x u _ ↦ (hasGradientAt_hEps hJ c hε.ne' hν x u).hasFDerivAt)
  have hcomm : ∫ x, L (gradhEps c ε ν x v) ∂μ = L (gradHEps c ε μ ν v) := by
    rw [gradHEps_def]; exact L.toContinuousLinearMap.integral_comp_comm hgrad_int
  rw [hcomm] at hres
  exact hres

/-- Fréchet derivative (Hessian) of `∇ H_ε`: `∇² H_ε(v) = ∫ ∇²_v h_ε(x, v) dμ(x)`. -/
theorem hasFDerivAt_gradHEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (gradHEps c ε μ ν)
      ((hessHEps c ε μ ν v).toEuclideanLin.toContinuousLinearMap) v := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  let E := EuclideanSpace ℝ (Fin J)
  let B : Fin J → Fin J → (E →L[ℝ] E) :=
    fun i j ↦ (Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap
  have hmat : ∀ (A : Matrix (Fin J) (Fin J) ℝ),
      A.toEuclideanLin.toContinuousLinearMap = ∑ i : Fin J, ∑ j : Fin J, A i j • B i j :=
    fun A ↦ by
      ext w k
      have hR : ∀ i j : Fin J,
          (∑ x : Fin J, (if i = k ∧ j = x then (1 : ℝ) else 0) * w.ofLp x) =
            if i = k then w.ofLp j else 0 := fun i j ↦ by
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi]
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, B, Matrix.single_apply, hR]
      simp
  have hint_H : ∀ (u : E) (i j : Fin J), Integrable (fun x ↦ hesshEps c ε ν x u i j) μ :=
    fun u i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas u i j
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ (hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap) μ := by
    simp_rw [hmat]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hint_H v i j).aestronglyMeasurable.smul_const _
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u x ↦ gradhEps c ε ν x u)
    (F' := fun u x ↦ (hesshEps c ε ν x u).toEuclideanLin.toContinuousLinearMap)
    Filter.univ_mem
    (Eventually.of_forall fun u ↦
      (integrable_gradhEps c ε μ hν hν_sum hc_meas u).aestronglyMeasurable)
    (integrable_gradhEps c ε μ hν hν_sum hc_meas v) hF'_meas
    (ae_of_all _ fun x u _ ↦ opNorm_hesshEps_le hJ c hε.le hν x u)
    (integrable_const ε⁻¹)
    (ae_of_all _ fun x u _ ↦ hasFDerivAt_gradhEps hJ c hε.ne' hν x u)
  have hint_F' : Integrable
      (fun x ↦ (hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap) μ := by
    simp_rw [hmat]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint_H v i j).smul_const _
  have heq_deriv : ∫ x, (hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap ∂μ =
      (hessHEps c ε μ ν v).toEuclideanLin.toContinuousLinearMap := by
    ext w i
    rw [ContinuousLinearMap.integral_apply hint_F']
    have hint_w : Integrable
        (fun x ↦ (hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap w) μ :=
      hint_F'.apply_continuousLinearMap w
    change (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ x, (hesshEps c ε ν x v).toEuclideanLin.toContinuousLinearMap w ∂μ) = _
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_w]
    simp only [EuclideanSpace.coe_proj, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, hessHEps_apply, LinearMap.coe_toContinuousLinearMap']
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_H v i j).mul_const (w.ofLp j)]
    refine Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _
  rw [heq_deriv] at hres
  exact hres

/-- Global convexity of `H_ε` on `EuclideanSpace ℝ (Fin J)`. -/
theorem convexOn_univ_HEps {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) :
    ConvexOn ℝ Set.univ (HEps c ε μ ν) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hu := integrable_hEps hJ c hε μ hν hc_int u
  have hv := integrable_hEps hJ c hε μ hν hc_int v
  have huv := integrable_hEps hJ c hε μ hν hc_int (a • u + b • v)
  simp only [HEps_def, smul_eq_mul]
  calc ∫ x, hEps c ε ν x (a • u + b • v) ∂μ
      ≤ ∫ x, (a * hEps c ε ν x u + b * hEps c ε ν x v) ∂μ :=
        integral_mono huv ((hu.const_mul a).add (hv.const_mul b)) fun x ↦
          (convexOn_univ_hEps hJ c hε.le hν x).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    _ = _ := by
        rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul, integral_const_mul]

/-- Symmetry of the population Hessian `∇² H_ε(v)`. -/
theorem hessHEps_isHermitian {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    (hessHEps c ε μ ν v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, hessHEps_apply, hessHEps_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hsym := (hesshEps_isHermitian c ε ν x v).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
  exact (congrFun (congrFun hsym j) i).symm

private lemma integrable_quad_hesshEps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v w : EuclideanSpace ℝ (Fin J))
    (hint : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x v i j) μ) :
    Integrable (fun x ↦ ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ) μ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hint i j).mul_const _).mul_const _

private lemma inner_hessHEps_eq_integral {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v w : EuclideanSpace ℝ (Fin J))
    (hint : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x v i j) μ) :
    ⟪w, (hessHEps c ε μ ν v).toEuclideanLin w⟫_ℝ =
      ∫ x, ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ ∂μ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessHEps_apply]
  have hint_prod : ∀ i j : Fin J,
      Integrable (fun x ↦ hesshEps c ε ν x v i j * w.ofLp j * w.ofLp i) μ := fun i j ↦
    ((hint i j).mul_const _).mul_const _
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_mul_const]

/-- Positive semidefiniteness of `∇² H_ε(v)`. -/
theorem hessHEps_posSemidef {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (hessHEps c ε μ ν v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hessHEps_isHermitian c ε μ ν v) fun u ↦ ?_
  let w : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 u
  have hinner : star u ⬝ᵥ (hessHEps c ε μ ν v).mulVec u =
      ⟪w, (hessHEps c ε μ ν v).toEuclideanLin w⟫_ℝ := by
    simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner, inner_hessHEps_eq_integral _ _ _ _ _ _
    fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas v i j]
  exact integral_nonneg fun x ↦ by
    simpa [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct,
      mul_comm] using (hesshEps_posSemidef hJ c hε hν x v).dotProduct_mulVec_nonneg u

/-- Largest eigenvalue bound `λ_max(∇² H_ε(v)) ≤ ε⁻¹`. -/
theorem eigMax_hessHEps_le {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    eigMax (hessHEps c ε μ ν v) ≤ ε⁻¹ := by
  refine eigMax_le_of_forall hJ _ fun w ↦ ?_
  have hint := fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas v i j
  rw [inner_hessHEps_eq_integral _ _ _ _ _ _ hint]
  calc ∫ x, ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ ∂μ
      ≤ ∫ _, (ε⁻¹ * ‖w‖ ^ 2 : ℝ) ∂μ :=
        integral_mono (integrable_quad_hesshEps _ _ _ _ _ _ hint) (integrable_const _) fun x ↦
          (rayleigh_le_eigMax _ w).trans
            (mul_le_mul_of_nonneg_right (eigMax_hesshEps_le hJ c hε hν x v) (sq_nonneg _))
    _ = ε⁻¹ * ‖w‖ ^ 2 := by simp

/-- The canonical unit vector `v_J` lies in the kernel of `∇² H_ε(v)`. -/
theorem hessHEps_mulVec_vJ {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (hessHEps c ε μ ν v).mulVec (vJ J).ofLp = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, hessHEps_apply, Pi.zero_apply]
  have hint : ∀ j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x v i j * (vJ J).ofLp j) μ :=
    fun j ↦ (integrable_hesshEps hJ c ε μ hν hc_meas v i j).mul_const _
  simp_rw [← integral_mul_const, ← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  have hzero : ∀ x : X, ∑ j : Fin J, hesshEps c ε ν x v i j * (vJ J).ofLp j = 0 :=
    fun x ↦ congrFun (hesshEps_mulVec_vJ hJ c ε hν x v) i
  simp_rw [hzero, integral_zero]

private lemma hessHEps_pos_on_vJOrth_aux {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) {w : EuclideanSpace ℝ (Fin J)} (hw : w ∈ vJOrth J)
    (hw0 : w ≠ 0) :
    0 < ⟪w, (hessHEps c ε μ ν v).toEuclideanLin w⟫_ℝ := by
  have hint := fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas v i j
  rw [inner_hessHEps_eq_integral _ _ _ _ _ _ hint]
  have hpos : ∀ x : X, 0 < ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ :=
    fun x ↦ hesshEps_pos_on_vJOrth_aux hJ c hε hν x v hw hw0
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le)
    (integrable_quad_hesshEps _ _ _ _ _ _ hint)).mpr ?_
  rw [show (Function.support fun x ↦ ⟪w, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun x ↦ (hpos x).ne', measure_univ]
  exact zero_lt_one

/-- Strict positive definiteness of `∇² H_ε(v)` restricted to `⟨v_J⟩ᗮ`. -/
theorem hessHEps_pos_on_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 2 ≤ J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) {w : EuclideanSpace ℝ (Fin J)} (hw : w ∈ vJOrth J)
    (hw0 : w ≠ 0) :
    0 < ⟪w, (hessHEps c ε μ ν v).toEuclideanLin w⟫_ℝ :=
  hessHEps_pos_on_vJOrth_aux (by omega) c hε μ hν hc_meas v hw hw0

/-- Strict positivity of `orthLambdaMin (∇² H_ε(v))` when `2 ≤ J`. -/
theorem orthLambdaMin_hessHEps_pos {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 2 ≤ J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    0 < orthLambdaMin (hessHEps c ε μ ν v) :=
  (orthLambdaMin_pos_iff hJ _).mpr fun _ hw hw0 ↦
    hessHEps_pos_on_vJOrth hJ c hε μ hν hc_meas v hw hw0

/-- The population Hessian `∇² H_ε(v)` has rank `J - 1`. -/
theorem rank_hessHEps {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 1 ≤ J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (hessHEps c ε μ ν v).rank = J - 1 :=
  rank_eq_sub_one_of_mulVec_vJ_of_pos_on_vJOrth hJ
    (hessHEps_mulVec_vJ hJ c ε μ hν hc_meas v)
    fun _ hw hw0 ↦ hessHEps_pos_on_vJOrth_aux hJ c hε μ hν hc_meas v hw hw0

private lemma integral_gibbsWeight_eq_of_gradHEps_eq_zero {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0) (j : Fin J) :
    ∫ x, (gibbsWeight c ε ν x vStar).ofLp j ∂μ = ν j := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hg_int : Integrable (fun x ↦ gibbsWeight c ε ν x vStar) μ :=
    Integrable.of_bound (aestronglyMeasurable_gibbsWeight c ε ν hc_meas vStar) 1
      (ae_of_all _ fun x ↦ norm_gibbsWeight_le_one hJ c ε hν x vStar)
  have hj_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp j) μ := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hg_int
  have h0 : ∫ x, gradhEps c ε ν x vStar ∂μ = 0 := by rw [← gradHEps_def]; exact hgrad
  have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) h0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    (integrable_gradhEps c ε μ hν hν_sum hc_meas vStar), map_zero] at hproj
  simp only [EuclideanSpace.coe_proj, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply] at hproj
  rw [integral_sub hj_int (integrable_const (ν j)), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_eq_zero] at hproj
  exact hproj

/-- Simplified Hessian formula at any critical point `∇ H_ε(v*) = 0`. -/
theorem hessHEps_eq_at_minimizer {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0) :
    hessHEps c ε μ ν vStar = ε⁻¹ • (Matrix.diagonal ν -
      Matrix.of fun i j ↦
        ∫ x, (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j ∂μ) := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hg_int : Integrable (fun x ↦ gibbsWeight c ε ν x vStar) μ :=
    Integrable.of_bound (aestronglyMeasurable_gibbsWeight c ε ν hc_meas vStar) 1
      (ae_of_all _ fun x ↦ norm_gibbsWeight_le_one hJ c ε hν x vStar)
  have hEpi := integral_gibbsWeight_eq_of_gradHEps_eq_zero c ε μ hν hν_sum hc_meas hgrad
  ext i j
  have hi_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int
  have hj_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp j) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hg_int
  have hij_int : Integrable
      (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j) μ := by
    refine Integrable.of_bound (hi_int.aestronglyMeasurable.mul hj_int.aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gibbsWeight_pos c ε hJ hν x vStar i).le,
      abs_of_nonneg (gibbsWeight_pos c ε hJ hν x vStar j).le]
    have hi1 := gibbsWeight_le_one c ε hν x vStar i
    have hj0 := (gibbsWeight_pos c ε hJ hν x vStar j).le
    have hj1 := gibbsWeight_le_one c ε hν x vStar j
    nlinarith
  rw [hessHEps_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    smul_eq_mul]
  simp_rw [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, integral_const_mul]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [integral_sub hi_int hij_int, hEpi i]
  · simp only [hij, ite_false]
    rw [zero_sub]; simp_rw [← neg_eq_zero_sub]; rw [integral_neg]

end PopulationCalculus

/-! ### 4. Shift Invariance, Coercivity, Unique Minimizer, and Semi-Dual Equivalence -/

section MinimizationAndDuality

/-- Translation invariance `H_ε(v + t 1_J) = H_ε(v)` along the constant diagonal direction. -/
theorem HEps_shift {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (v : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HEps c ε μ ν (v + WithLp.toLp 2 fun _ ↦ t) = HEps c ε μ ν v := by
  simp_rw [HEps_def, hEps_shift c hε hν hν_sum]

/-- Invariance of `H_ε` under orthogonal projection onto `⟨v_J⟩ᗮ`. -/
theorem HEps_projJ {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (v : EuclideanSpace ℝ (Fin J)) :
    HEps c ε μ ν ((projJ J).toEuclideanLin v) = HEps c ε μ ν v := by
  have hdecomp : v = (projJ J).toEuclideanLin v +
      WithLp.toLp 2 fun _ ↦ ⟪vJ J, v⟫_ℝ * (Real.sqrt J)⁻¹ := by
    ext i; rw [projJ_mulVec]; simp [vJ_ofLp_apply]
  nth_rw 2 [hdecomp]
  exact (HEps_shift c hε μ hν hν_sum _ _).symm

private lemma lineDeriv_HEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (v₀ w : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w)) ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t ∧
    HasDerivAt (fun s ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ)
      ⟪w, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ t := by
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hγ : HasDerivAt (fun s : ℝ ↦ v₀ + s • w) w t := by
    have h1 := ((hasDerivAt_id t).smul_const w).const_add v₀
    exact h1.congr_deriv (by simp)
  have hg_comp : HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w))
      ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t := by
    refine ((hasGradientAt_HEps c hε μ hν hν_sum hc_int
      (v₀ + t • w)).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨hg_comp, ?_⟩
  have hgrad_d := (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas (v₀ + t • w)).comp_hasDerivAt t hγ
  have hd2 : HasDerivAt (fun s ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ)
      ⟪w, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ t := by
    have heq : (fun s : ℝ ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ) =
        (innerSL ℝ w) ∘ gradHEps c ε μ ν ∘ fun s : ℝ ↦ v₀ + s • w :=
      funext fun _ ↦ real_inner_comm _ _
    rw [heq]
    exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hgrad_d
  exact hd2

/-- Strict convexity of `H_ε` restricted to `⟨v_J⟩ᗮ`. -/
theorem strictConvexOn_HEps_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) :
    StrictConvexOn ℝ (vJOrth J : Set (EuclideanSpace ℝ (Fin J))) (HEps c ε μ ν) := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  refine ⟨(vJOrth J).convex, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin J) := v - u
  have hw : w ∈ vJOrth J := (vJOrth J).sub_mem hv hu
  have hw0 : w ≠ 0 := sub_ne_zero.mpr huv.symm
  let φ : ℝ → ℝ := fun t ↦ HEps c ε μ ν (u + t • w)
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradHEps c ε μ ν (u + t • w), w⟫_ℝ
  have hderiv := fun t ↦ lineDeriv_HEps c hε μ hν hν_sum hc_int u w t
  have hφ'_mono : StrictMono φ' := strictMono_of_deriv_pos fun t ↦ by
    rw [(hderiv t).2.deriv]
    exact hessHEps_pos_on_vJOrth_aux hJ c hε μ hν hc_meas (u + t • w) hw hw0
  have hφ'_eq : φ' = deriv φ := funext fun t ↦ (hderiv t).1.deriv.symm
  have hsc : StrictConvexOn ℝ Set.univ φ :=
    (hφ'_eq ▸ hφ'_mono).strictConvexOn_univ_of_deriv
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).1.continuousAt)
  have hcomb : a • u + b • v = u + b • w := by
    dsimp [w]; rw [show a = 1 - b by linarith]; module
  have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  rw [hcomb]
  simpa [φ, w] using hlt

/-- Explicit linear coercivity of `H_ε` on `⟨v_J⟩ᗮ`. -/
theorem HEps_linear_coercive_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) :
    ∃ α > 0, ∃ C : ℝ, ∀ v ∈ vJOrth J, α * ‖v‖ - C ≤ HEps c ε μ ν v := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hJ) with hJ1 | hJ2
  · refine ⟨1, one_pos, |HEps c ε μ ν 0|, fun v hv ↦ ?_⟩
    have hv0 : v = 0 := by
      ext j
      have h0 : j = ⟨0, hJ⟩ := Fin.ext (by omega)
      have hsum := (mem_vJOrth_iff hJ v).mp hv
      have hu : (Finset.univ : Finset (Fin J)) = {⟨0, hJ⟩} := by
        ext k; simp [Fin.ext_iff]; omega
      rw [hu, Finset.sum_singleton] at hsum; simpa [h0] using hsum
    subst hv0; simp [neg_abs_le]
  · have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    let νmin : ℝ := Finset.univ.inf' hne ν
    have hνmin_pos : 0 < νmin := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne ν
      change Finset.univ.inf' hne ν = ν j₀ at hj₀
      rw [show νmin = ν j₀ from hj₀]; exact hν j₀
    have hJ2r : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
    have hJ1pos : (0 : ℝ) < (J : ℝ) - 1 := by linarith
    let α : ℝ := νmin / ((J : ℝ) - 1)
    let C : ℝ := -(ε + ε * Real.log νmin - ∑ k : Fin J, ∫ x, |c x k| ∂μ)
    refine ⟨α, div_pos hνmin_pos hJ1pos, C, fun v hv ↦ ?_⟩
    obtain ⟨jM, _, hjM⟩ := Finset.exists_mem_eq_sup' hne v.ofLp
    let M : ℝ := v.ofLp jM
    have hv_le_M : ∀ k : Fin J, v.ofLp k ≤ M := fun k ↦ by
      simpa only [M, hjM] using Finset.le_sup' v.ofLp (Finset.mem_univ k)
    have hsumv : ∑ k : Fin J, v.ofLp k = 0 := (mem_vJOrth_iff hJ v).mp hv
    have hM0 : 0 ≤ M := by
      by_contra hlt; push Not at hlt
      have hlt_sum : ∑ k : Fin J, v.ofLp k < 0 :=
        (Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ (hv_le_M k).trans_lt hlt).trans_eq (by simp)
      linarith
    have habs_le : ∀ i : Fin J, |v.ofLp i| ≤ ((J : ℝ) - 1) * M := fun i ↦ by
      have hi_low : -(((J : ℝ) - 1) * M) ≤ v.ofLp i := by
        have hsplit := Finset.add_sum_erase Finset.univ v.ofLp (Finset.mem_univ i)
        have hrest : ∑ k ∈ Finset.univ.erase i, v.ofLp k ≤ ((J : ℝ) - 1) * M := by
          calc ∑ k ∈ Finset.univ.erase i, v.ofLp k
              ≤ ∑ _ ∈ Finset.univ.erase i, M := Finset.sum_le_sum fun k _ ↦ hv_le_M k
            _ = ((J : ℝ) - 1) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      exact abs_le.mpr ⟨hi_low, by nlinarith [hv_le_M i, hM0, hJ2r]⟩
    have hnorm_le : ‖v‖ ≤ (J : ℝ) * (((J : ℝ) - 1) * M) := by
      have hsq : ‖v‖ ^ 2 ≤ ((J : ℝ) * (((J : ℝ) - 1) * M)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin J, ‖v.ofLp i‖ ^ 2
            = ∑ i : Fin J, (v.ofLp i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _ : Fin J, (((J : ℝ) - 1) * M) ^ 2 := Finset.sum_le_sum fun i _ ↦
              sq_le_sq' (by linarith [abs_le.mp (habs_le i)]) (abs_le.mp (habs_le i)).2
          _ = (J : ℝ) * (((J : ℝ) - 1) * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((J : ℝ) * (((J : ℝ) - 1) * M)) ^ 2 := by
              have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
              nlinarith [sq_nonneg (((J : ℝ) - 1) * M)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hgap : α * ‖v‖ ≤ M - ∑ k : Fin J, ν k * v.ofLp k := by
      have h1 : α * ‖v‖ ≤ νmin * (J : ℝ) * M := by
        calc α * ‖v‖ ≤ α * ((J : ℝ) * (((J : ℝ) - 1) * M)) :=
              mul_le_mul_of_nonneg_left hnorm_le (div_pos hνmin_pos hJ1pos).le
          _ = νmin * (J : ℝ) * M := by dsimp [α]; field_simp [hJ1pos.ne']
      have hM_sum : M - ∑ k : Fin J, ν k * v.ofLp k = ∑ k : Fin J, ν k * (M - v.ofLp k) := by
        calc M - ∑ k : Fin J, ν k * v.ofLp k
            = (∑ k : Fin J, ν k) * M - ∑ k : Fin J, ν k * v.ofLp k := by rw [hν_sum, one_mul]
          _ = ∑ k : Fin J, (ν k * M - ν k * v.ofLp k) := by
              rw [Finset.sum_mul, Finset.sum_sub_distrib]
          _ = ∑ k : Fin J, ν k * (M - v.ofLp k) := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hM_sum]
      have h2 : νmin * (J : ℝ) * M ≤ ∑ k : Fin J, ν k * (M - v.ofLp k) := by
        calc νmin * (J : ℝ) * M
            = ∑ k : Fin J, νmin * (M - v.ofLp k) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumv, mul_zero,
                sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ k : Fin J, ν k * (M - v.ofLp k) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (Finset.inf'_le ν (Finset.mem_univ k))
                (sub_nonneg.mpr (hv_le_M k))
      exact h1.trans h2
    have hpt : ∀ x : X, ε + ε * Real.log νmin - ∑ k : Fin J, |c x k| + α * ‖v‖ ≤ hEps c ε ν x v :=
      fun x ↦ by
        rw [hEps_eq_logSumExp c ε hν]
        have hjM_le := Finset.le_logSumExp (fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j))
          (Finset.mem_univ jM)
        have hlog_nu : Real.log νmin ≤ Real.log (ν jM) :=
          Real.log_le_log hνmin_pos (Finset.inf'_le ν (Finset.mem_univ jM))
        have hcx_le : c x jM ≤ ∑ k : Fin J, |c x k| :=
          (le_abs_self (c x jM)).trans (Finset.single_le_sum (f := fun k ↦ |c x k|)
            (fun k _ ↦ abs_nonneg (c x k)) (Finset.mem_univ jM))
        have hsum_comm : ∑ k : Fin J, v.ofLp k * ν k = ∑ k : Fin J, ν k * v.ofLp k :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hsum_comm]
        have hlse_mul : ε * ((M - c x jM) / ε + Real.log νmin) ≤
            ε * Finset.univ.logSumExp (fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j)) :=
          mul_le_mul_of_nonneg_left (by linarith [hjM_le, hlog_nu]) hε.le
        rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hlse_mul
        linarith [hgap, hcx_le]
    have hint_cabs : Integrable (fun x ↦ ∑ k : Fin J, |c x k|) μ :=
      integrable_finsetSum Finset.univ fun k _ ↦ (hc_int k).abs
    have hint_sub : Integrable (fun x ↦ ε + ε * Real.log νmin - ∑ k : Fin J, |c x k|) μ :=
      (integrable_const _).sub hint_cabs
    have hint_lb : Integrable (fun x ↦ ε + ε * Real.log νmin - ∑ k : Fin J, |c x k| + α * ‖v‖) μ :=
      hint_sub.add (integrable_const _)
    have hint_int := integral_mono hint_lb (integrable_hEps hJ c hε μ hν hc_int v) hpt
    have hsplit :
        ∫ x, (ε + ε * Real.log νmin - ∑ k : Fin J, |c x k| + α * ‖v‖) ∂μ = α * ‖v‖ - C := by
      rw [integral_add hint_sub (integrable_const _),
        integral_sub (integrable_const _) hint_cabs, integral_const, integral_const, probReal_univ,
        smul_eq_mul, smul_eq_mul, one_mul, one_mul,
        integral_finsetSum Finset.univ fun k _ ↦ (hc_int k).abs]
      dsimp only [C]; ring
    rw [hsplit, ← HEps_def] at hint_int
    exact hint_int

/-- Any minimizer of `H_ε` on `⟨v_J⟩ᗮ` is a global minimizer on `ℝ^J`. -/
theorem isMinOn_univ_of_isMinOn_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {vStar : EuclideanSpace ℝ (Fin J)}
    (hmin : IsMinOn (HEps c ε μ ν) (vJOrth J) vStar) :
    IsMinOn (HEps c ε μ ν) Set.univ vStar := fun v _ ↦ by
  change HEps c ε μ ν vStar ≤ HEps c ε μ ν v
  rw [← HEps_projJ c hε μ hν hν_sum v]
  exact hmin (projJ_mem_vJOrth (fin_pos_of_sum_eq_one hν_sum) v)

/-- Any global minimizer of `H_ε` satisfies `∇ H_ε(v*) = 0`. -/
theorem gradHEps_eq_zero_of_isMinOn {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hmin : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    gradHEps c ε μ ν vStar = 0 := by
  have hzero := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int vStar).hasFDerivAt
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin J))).injective (by simpa using hzero)

/-- Conversely, any critical point `∇ H_ε(v*) = 0` is a global minimizer of `H_ε`. -/
theorem isMinOn_univ_of_gradHEps_eq_zero {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hgrad : gradHEps c ε μ ν vStar = 0) :
    IsMinOn (HEps c ε μ ν) Set.univ vStar := fun v _ ↦ by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  let φ : ℝ → ℝ := fun t ↦ HEps c ε μ ν (vStar + t • (v - vStar))
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : vStar + (a * s + b * t) • (v - vStar) =
        a • (vStar + s • (v - vStar)) + b • (vStar + t • (v - vStar)) := by
      calc vStar + (a * s + b * t) • (v - vStar)
          = (a + b) • vStar + (a * s + b * t) • (v - vStar) := by rw [hab, one_smul]
        _ = _ := by module
    dsimp [φ]; rw [hpt]
    exact (convexOn_univ_HEps hJ c hε μ hν hc_int).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hγ : HasDerivAt (fun t : ℝ ↦ vStar + t • (v - vStar)) (v - vStar) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (v - vStar)).const_add vStar
    exact h1.congr_deriv (by simp)
  have hφ0 : HasDerivAt φ 0 0 := by
    have hg := (hasGradientAt_HEps c hε μ hν hν_sum hc_int vStar).hasFDerivAt
    rw [hgrad, map_zero] at hg
    have hg0 : HasFDerivAt (HEps c ε μ ν) (0 : EuclideanSpace ℝ (Fin J) →L[ℝ] ℝ)
        (vStar + (0 : ℝ) • (v - vStar)) := by rwa [zero_smul, add_zero]
    refine (hg0.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have hslope := hconv_φ.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hφ0
  rw [slope_def_field, sub_zero, div_one] at hslope
  have h0 : φ 0 = HEps c ε μ ν vStar := by simp [φ]
  have h1 : φ 1 = HEps c ε μ ν v := by simp [φ]
  change HEps c ε μ ν vStar ≤ HEps c ε μ ν v
  linarith [hslope, h0, h1]

/-- Existence and uniqueness of the minimizer of `H_ε` on `⟨v_J⟩ᗮ`. -/
theorem existsUnique_minimizer_HEps_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) :
    ∃! vStar : EuclideanSpace ℝ (Fin J),
      vStar ∈ vJOrth J ∧ IsMinOn (HEps c ε μ ν) (vJOrth J) vStar := by
  obtain ⟨α, hα, C, hcoerc⟩ := HEps_linear_coercive_vJOrth c hε μ hν hν_sum hc_int
  let M₀ : ℝ := HEps c ε μ ν 0
  let R : ℝ := max 0 ((M₀ + C) / α)
  let K : Set (EuclideanSpace ℝ (Fin J)) :=
    (vJOrth J : Set (EuclideanSpace ℝ (Fin J))) ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin J)) R).inter_left
    (Submodule.isClosed_of_finiteDimensional _)
  have h0K : (0 : EuclideanSpace ℝ (Fin J)) ∈ K :=
    ⟨(vJOrth J).zero_mem, Metric.mem_closedBall_self (le_max_left 0 _)⟩
  have hcont : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  obtain ⟨vStar, hvStar_K, hvStar_minK⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hvStar_min : IsMinOn (HEps c ε μ ν) (vJOrth J) vStar := fun v hv ↦ by
    by_cases hvR : ‖v‖ ≤ R
    · exact hvStar_minK ⟨hv, by simpa [Metric.mem_closedBall, dist_zero_right] using hvR⟩
    · push Not at hvR
      have hgt : (M₀ + C) / α < ‖v‖ := (le_max_right 0 _).trans_lt hvR
      have hM : M₀ < α * ‖v‖ - C := by linarith [(div_lt_iff₀ hα).mp hgt]
      exact (hvStar_minK h0K).trans (hM.le.trans (hcoerc v hv))
  refine ⟨vStar, ⟨hvStar_K.1, hvStar_min⟩, fun w ⟨hw_orth, hw_min⟩ ↦ ?_⟩
  by_contra hne
  have heq : HEps c ε μ ν w = HEps c ε μ ν vStar :=
    le_antisymm (hw_min hvStar_K.1) (hvStar_min hw_orth)
  have hmid := (strictConvexOn_HEps_vJOrth c hε μ hν hν_sum hc_int).2 hw_orth hvStar_K.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hge : HEps c ε μ ν vStar ≤ HEps c ε μ ν ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • vStar) :=
    hvStar_min ((vJOrth J).add_mem ((vJOrth J).smul_mem _ hw_orth)
      ((vJOrth J).smul_mem _ hvStar_K.1))
  simp only [smul_eq_mul] at hmid
  linarith [hge, heq, hmid]

/-- Quadratic upper bound `H_ε(v) - H_ε(v*) ≤ (2ε)⁻¹ ‖v - v*‖²` around a global minimizer `v*`. -/
theorem HEps_sub_min_le {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (v : EuclideanSpace ℝ (Fin J)) :
    HEps c ε μ ν v - HEps c ε μ ν vStar ≤ (2 * ε)⁻¹ * ‖v - vStar‖ ^ 2 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 := gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar
  let w : EuclideanSpace ℝ (Fin J) := v - vStar
  let C : ℝ := ε⁻¹ * ‖w‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ - C * t
  let h : ℝ → ℝ := fun t ↦ HEps c ε μ ν (vStar + t • w) - (C / 2) * t ^ 2
  have hderiv := fun t ↦ lineDeriv_HEps c hε μ hν hν_sum hc_int vStar w t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (⟪w, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ - C) t :=
    fun t ↦
      have hlin : HasDerivAt (fun y : ℝ ↦ C * y) C t := by
        simpa using (hasDerivAt_id t).const_mul C
      (hderiv t).2.sub hlin
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hg_deriv t).deriv]
    have hray := rayleigh_le_eigMax (hessHEps c ε μ ν (vStar + t • w)) w
    have heig := eigMax_hessHEps_le hJ c hε.le μ hν hc_meas (vStar + t • w)
    nlinarith [sq_nonneg ‖w‖]
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t) t := fun t ↦
    (hderiv t).1.sub (((hasDerivAt_pow 2 t).const_mul (C / 2)).congr_deriv (by ring))
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hh_deriv t).deriv]
    have hg0 : g 0 = 0 := by simp [g, hgrad0]
    exact (hg_anti (Set.left_mem_Icc.mpr zero_le_one) (interior_subset ht)
      (interior_subset ht).1).trans_eq hg0
  have h10 := hh_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0val : h 0 = HEps c ε μ ν vStar := by simp [h]
  have h1val : h 1 = HEps c ε μ ν v - (2 * ε)⁻¹ * ‖v - vStar‖ ^ 2 := by
    simp only [h, one_smul, add_sub_cancel, one_pow, mul_one, C, w]; ring
  linarith

private lemma lintegral_targetMeasure {J : ℕ} {ν : Fin J → ℝ} (f : Fin J → ℝ≥0∞) :
    ∫⁻ j, f j ∂(targetMeasure ν) = ∑ j : Fin J, ENNReal.ofReal (ν j) * f j := by
  rw [targetMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete), smul_eq_mul]

private lemma integral_targetMeasure {J : ℕ} {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    (ψ : Fin J → ℝ) :
    ∫ j, ψ j ∂(targetMeasure ν) = ∑ j : Fin J, ν j * ψ j := by
  rw [targetMeasure_def, ← Measure.sum_fintype,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hν j), smul_eq_mul]

private lemma aemeasurable_prod_cost_of_aestronglyMeasurable {X : Type*} [MeasurableSpace X]
    {J : ℕ} {μ : Measure X} {ν : Fin J → ℝ} {c : X → Fin J → ℝ}
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) :
    AEMeasurable (fun z : X × Fin J ↦ ENNReal.ofReal (c z.1 z.2)) (μ.prod (targetMeasure ν)) := by
  let f_mk : Fin J → X → ℝ := fun j ↦ (hc_meas j).aemeasurable.mk (fun x ↦ c x j)
  let g : X × Fin J → ℝ := fun z ↦ ∑ j : Fin J, if z.2 = j then f_mk j z.1 else 0
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
      (measurable_snd (measurableSet_singleton j))
      ((hc_meas j).aemeasurable.measurable_mk.comp measurable_fst) measurable_const
  have hae : (fun z : X × Fin J ↦ ENNReal.ofReal (c z.1 z.2)) =ᵐ[μ.prod (targetMeasure ν)]
      fun z ↦ ENNReal.ofReal (g z) := by
    have hμ : ∀ᵐ x ∂μ, ∀ j : Fin J, c x j = f_mk j x :=
      ae_all_iff.mpr fun j ↦ (hc_meas j).aemeasurable.ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with z hz
    have hsum : g z = f_mk z.2 z.1 := by simp [g]
    rw [hsum, hz z.2]
  exact (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable.congr hae.symm

/-- Semi-dual equivalence `W_ε(μ, ν) = -H_ε(v*)` for nonnegative integrable costs (unbounded
costs allowed). -/
theorem primalOTCost_eq_neg_HEps_minimizer {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_nonneg : ∀ x j, 0 ≤ c x j) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    primalOTCost c ε μ ν = -HEps c ε μ ν vStar := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one hν_sum
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hν_prob : IsProbabilityMeasure (targetMeasure ν) :=
    isProbabilityMeasure_targetMeasure (fun j ↦ (hν j).le) hν_sum
  have hgrad0 := gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar
  have hEpi := integral_gibbsWeight_eq_of_gradHEps_eq_zero c ε μ hν hν_sum hc_meas hgrad0
  let c' : X × Fin J → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z.1 z.2)
  let ε' : ℝ≥0 := ε.toNNReal
  have hε'_coe : (ε' : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hε'_ne : ε' ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hε)
  let φ : X → ℝ :=
    fun x ↦ -ε * Real.log (∑ k : Fin J, ν k * Real.exp ((vStar.ofLp k - c x k) / ε))
  let ψ : Fin J → ℝ := fun j ↦ vStar.ofLp j
  have hφ_eq : ∀ x : X, φ x = (ε - hEps c ε ν x vStar) - ∑ j : Fin J, vStar.ofLp j * ν j :=
    fun x ↦ by dsimp only [φ]; rw [hEps_def]; ring
  have hφ_fun : φ = fun x ↦ (ε - hEps c ε ν x vStar) - ∑ j : Fin J, vStar.ofLp j * ν j :=
    funext hφ_eq
  have hφ_int : Integrable φ μ := by
    rw [hφ_fun]
    exact ((integrable_const ε).sub (integrable_hEps hJ c hε μ hν hc_int vStar)).sub
      (integrable_const _)
  have hψ_int : Integrable ψ (targetMeasure ν) := Integrable.of_finite
  let dens : X × Fin J → ℝ := fun z ↦ Real.exp ((φ z.1 + ψ z.2 - (c' z).toReal) / ε')
  have hdens_eq : ∀ x j, dens (x, j) = (gibbsWeight c ε ν x vStar).ofLp j / ν j := fun x j ↦ by
    have hSpos := sum_nu_exp_pos hJ c ε hν x vStar
    dsimp only [dens, c']
    rw [ENNReal.toReal_ofReal (hc_nonneg x j), hε'_coe, gibbsWeight_apply]
    have hsplit : (φ x + ψ j - c x j) / ε =
        (-Real.log (∑ k : Fin J, ν k * Real.exp ((vStar.ofLp k - c x k) / ε))) +
          ((vStar.ofLp j - c x j) / ε) := by dsimp only [φ, ψ]; field_simp [hε.ne']; ring
    rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log hSpos, inv_mul_eq_div]
    field_simp [(hν j).ne']
  have hc'_aem := aemeasurable_prod_cost_of_aestronglyMeasurable hc_meas (ν := ν)
  have hdens_aem : AEMeasurable (fun z ↦ ENNReal.ofReal (dens z)) (μ.prod (targetMeasure ν)) := by
    have h1 := hφ_int.aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := targetMeasure ν))
    have h2 := (Measurable.of_discrete (f := ψ)).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := targetMeasure ν))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        (((h1.add h2).sub hc'_aem.ennreal_toReal).div_const _))
  let π : Measure (X × Fin J) :=
    (μ.prod (targetMeasure ν)).withDensity fun z ↦ ENNReal.ofReal (dens z)
  have hrow : ∀ᵐ x ∂μ, ∫⁻ j, ENNReal.ofReal (dens (x, j)) ∂(targetMeasure ν) = 1 :=
    ae_of_all _ fun x ↦ by
      rw [lintegral_targetMeasure]; simp_rw [hdens_eq]
      calc ∑ j : Fin J, ENNReal.ofReal (ν j) *
              ENNReal.ofReal ((gibbsWeight c ε ν x vStar).ofLp j / ν j)
          = ∑ j : Fin J, ENNReal.ofReal ((gibbsWeight c ε ν x vStar).ofLp j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← ENNReal.ofReal_mul (hν j).le, mul_div_cancel₀ _ (hν j).ne']
        _ = ENNReal.ofReal (∑ j : Fin J, (gibbsWeight c ε ν x vStar).ofLp j) :=
            (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (gibbsWeight_pos c ε hJ hν x vStar j).le).symm
        _ = 1 := by rw [gibbsWeight_sum_eq_one c ε hJ hν x vStar, ENNReal.ofReal_one]
  have hcol : ∀ᵐ j ∂(targetMeasure ν), ∫⁻ x, ENNReal.ofReal (dens (x, j)) ∂μ = (1 : ℝ≥0∞) :=
    ae_of_all _ fun j ↦ by
      simp_rw [hdens_eq]
      have hint_j : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp j / ν j) μ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
          (Integrable.of_bound (aestronglyMeasurable_gibbsWeight c ε ν hc_meas vStar) 1
            (ae_of_all _ fun x ↦ norm_gibbsWeight_le_one hJ c ε hν x vStar))).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_j
        (ae_of_all _ fun x ↦ div_nonneg (gibbsWeight_pos c ε hJ hν x vStar j).le (hν j).le),
        integral_div, hEpi j, div_self (hν j).ne', ENNReal.ofReal_one]
  have hπ : TauCeti.IsCoupling π μ (targetMeasure ν) :=
    TauCeti.isCoupling_withDensity_of_lintegral_eq (by simp) hdens_aem hrow hcol
  have hot := TauCeti.entropicTransportCost_eq_ofReal_of_eq_withDensity
    (c := c') (ε := ε') hπ hc'_aem (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top) hε'_ne
    rfl hφ_int hψ_int
  have hdual : TauCeti.kantorovichDualValue μ (targetMeasure ν) φ ψ = ε - HEps c ε μ ν vStar := by
    rw [TauCeti.kantorovichDualValue_def, hφ_fun]
    dsimp only
    have hh_int : Integrable (fun x ↦ hEps c ε ν x vStar) μ :=
      integrable_hEps hJ c hε μ hν hc_int vStar
    have h1 : Integrable (fun x ↦ ε - hEps c ε ν x vStar) μ := (integrable_const ε).sub hh_int
    rw [integral_sub h1 (integrable_const _),
      integral_sub (integrable_const ε) hh_int, integral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul, one_mul, one_mul, integral_targetMeasure (fun j ↦ (hν j).le),
      ← HEps_def]
    have hswap : ∑ j : Fin J, ν j * ψ j = ∑ j : Fin J, vStar.ofLp j * ν j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hswap]; ring
  have hnonneg : 0 ≤ ε - HEps c ε μ ν vStar := by
    have h0_le : HEps c ε μ ν 0 ≤ ε := by
      have hpt0 : ∀ x : X, hEps c ε ν x 0 ≤ ε := fun x ↦ by
        rw [hEps_def]
        have hsum_le :
            ∑ j : Fin J, ν j * Real.exp (((0 : EuclideanSpace ℝ (Fin J)).ofLp j - c x j) / ε) ≤
              1 := by
          calc ∑ j : Fin J, ν j * Real.exp ((0 - c x j) / ε)
              ≤ ∑ j : Fin J, ν j * 1 := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (by linarith [hc_nonneg x j]) hε.le)) (hν j).le
            _ = 1 := by simp [hν_sum]
        have hlog0 := Real.log_nonpos (sum_nu_exp_pos hJ c ε hν x 0).le hsum_le
        have hlin0 : ∑ j : Fin J, (0 : EuclideanSpace ℝ (Fin J)).ofLp j * ν j = 0 := by simp
        nlinarith [hε]
      calc HEps c ε μ ν 0 = ∫ x, hEps c ε ν x 0 ∂μ := HEps_def _ _ _ _ _
        _ ≤ ∫ _, ε ∂μ := integral_mono
            (integrable_hEps hJ c hε μ hν hc_int 0) (integrable_const ε) hpt0
        _ = ε := by simp
    exact sub_nonneg.mpr ((hvStar (Set.mem_univ (0 : EuclideanSpace ℝ (Fin J)))).trans h0_le)
  rw [primalOTCost_def, hot, hdual, ENNReal.toReal_ofReal hnonneg]; ring

end MinimizationAndDuality

end Papers.arxiv_2107_05291
