module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.ContinuousFlowProperties

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Riemannian Gradient-Flow Structure of Continuous Lohe Flows

Formalizes Propositions 2.5(i) and 2.8(i) of
`arXiv:2110.12366v3`: the Riemannian gradient-flow representations and energy dissipation laws for
the homogeneous continuous Lohe matrix system `(B-4)` on `\mathbf{U}(d)^N` and the homogeneous
continuous Lohe sphere system `(B-6)` on `(\mathbb{S}^{d-1})^N`, proved under standard Lean axioms.

## Main declarations

- Sphere gradient-flow structure (Proposition 2.8(i)): `spherePotential_eq_sum`,
  `spherePotentialGradCLM`, `hasFDerivAt_spherePotential`, `hasDerivAt_spherePotential_line`,
  `fderiv_spherePotential_apply`, `sphereTangentProj_orthogonal_proj`,
  `sphereRhs_eq_neg_sphereTangentProj_grad`, `hasDerivAt_spherePotential_along_sol`,
  `sphereGradientFlow_dissipation`.
- Matrix gradient-flow structure (Proposition 2.5(i)):
  `im_sum_trace_conjTranspose_mul_eq_zero`, `matrixOrderParamSq_eq_frobNorm_matrixMean_sq`,
  `matrixPotentialGradCLM`, `hasFDerivAt_matrixPotential`, `hasDerivAt_matrixPotential_line`,
  `fderiv_matrixPotential_apply`, `unitaryTangentProj_orthogonal_proj`,
  `matrixRhs_eq_neg_unitaryTangentProj_grad`, `hasDerivAt_matrixPotential_along_sol`,
  `matrixGradientFlow_dissipation`.

## Source correspondence

Corresponds to Sections 2.1 and 2.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Proposition 2.5(i) (`\label{P2.3}`, lines 254–266).
- Proposition 2.8(i) (`\label{P2.5}`, lines 365–385).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

/-! ### Section 2.2 & 2.1: Propositions 2.8(i) and 2.5(i) — Riemannian Gradient Flow Structure -/

section GradientFlowStructure

variable {N d : ℕ}

/-- Pairwise inner-product expansion `(B-7)` of `spherePotential`:
`\mathcal{V}_s(\mathcal{X}) = -\frac{\kappa}{2 N} \sum_{i, j} \langle x_i, x_j \rangle`. -/
theorem spherePotential_eq_sum [NeZero N] (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    spherePotential κ x =
      -(κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, inner ℝ (x i) (x j) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [spherePotential_def, sphereOrderParam_def, ← real_inner_self_eq_norm_sq, sphereMean_def,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sum]
  simp_rw [sum_inner]; rw [Finset.sum_comm]; field_simp [hN]

/-- Differential `D \mathcal{V}_s(x)` as a continuous `ℝ`-linear functional on
`Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spherePotentialGradCLM (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  ∑ i : Fin N, (innerSL ℝ (-κ • sphereMean x)).comp (ContinuousLinearMap.proj i)

@[simp]
theorem spherePotentialGradCLM_apply (κ : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    spherePotentialGradCLM κ x v = ∑ i : Fin N, inner ℝ (-κ • sphereMean x) (v i) := by
  simp only [spherePotentialGradCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]

/-- Fréchet derivative witness for `spherePotential κ`. -/
theorem hasFDerivAt_spherePotential [NeZero N] (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (spherePotential κ) (spherePotentialGradCLM κ x) x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let meanCLM : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((N : ℝ)⁻¹) • ∑ j : Fin N, ContinuousLinearMap.proj j
  have hmean : HasFDerivAt sphereMean meanCLM x := by
    rw [show sphereMean = ⇑meanCLM from by ext y a; simp [sphereMean_def, meanCLM]]
    exact meanCLM.hasFDerivAt
  have hsq := hmean.norm_sq.const_mul (-(κ / 2) * (N : ℝ))
  rw [show (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦ -(κ / 2) * (N : ℝ) * ‖sphereMean z‖ ^ 2) =
    spherePotential κ from funext fun z ↦ by rw [spherePotential_def, sphereOrderParam_def]] at hsq
  refine hsq.congr_fderiv ?_
  ext v
  have h1 : ((-(κ / 2) * (N : ℝ)) • ((2 : ℕ) • ((innerSL ℝ) (sphereMean x) ∘SL meanCLM))) v =
      -(κ / 2) * (N : ℝ) * (2 * inner ℝ (sphereMean x) (meanCLM v)) := by
    change (-(κ / 2) * (N : ℝ)) • (2 • inner ℝ (sphereMean x) (meanCLM v)) = _
    simp [smul_eq_mul]
  rw [h1, spherePotentialGradCLM_apply]
  simp only [meanCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, inner_smul_right, inner_sum]
  field_simp [hN]
  simp [inner_smul_left, Finset.mul_sum]

/-- Directional derivative of `spherePotential κ` along perturbation `v`. -/
theorem hasDerivAt_spherePotential_line [NeZero N] (κ : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ spherePotential κ (x + s • v))
      (∑ i : Fin N, inner ℝ (-κ • sphereMean x) (v i)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt (spherePotential κ) (spherePotentialGradCLM κ x) (x + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_spherePotential κ x
  exact (hf.comp_hasDerivAt 0 h1).congr_deriv (spherePotentialGradCLM_apply κ x v)

/-- Fréchet derivative of `spherePotential κ` at `x`:
`D \mathcal{V}_s(x)(v) = \sum_{i=1}^N \langle -\kappa x_c, v_i \rangle`. -/
theorem fderiv_spherePotential_apply [NeZero N] (κ : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (spherePotential κ) x ∧
      fderiv ℝ (spherePotential κ) x v = ∑ i : Fin N, inner ℝ (-κ • sphereMean x) (v i) :=
  ⟨(hasFDerivAt_spherePotential κ x).differentiableAt,
    by rw [(hasFDerivAt_spherePotential κ x).fderiv, spherePotentialGradCLM_apply]⟩

/-- Orthogonal projection properties of `sphereTangentProj x` onto `T_x \mathbb{S}^{d-1} = x^\perp`
when `‖x‖ = 1`: tangency, identity on `x^\perp`, and orthogonality of the residual to `x^\perp`. -/
theorem sphereTangentProj_orthogonal_proj {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (sphereTangentProj x y) = 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin d), inner ℝ x w = 0 → sphereTangentProj x w = w) ∧
      ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ x w = 0 →
        inner ℝ (y - sphereTangentProj x y) w = 0 := by
  refine ⟨?_, fun w hw ↦ by simp [sphereTangentProj_def, hw], fun w hw ↦ ?_⟩
  · rw [sphereTangentProj_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  · have hres : y - sphereTangentProj x y = inner ℝ x y • x := by
      rw [sphereTangentProj_def, sub_sub_cancel]
    rw [hres, inner_smul_left, RCLike.conj_to_real, hw, mul_zero]

/-- **Proposition 2.8(i)** (`\label{P2.5}`, gradient vector-field identity): the right-hand side of
`(B-6)` equals the negative tangential projection of the Euclidean gradient `-\kappa x_c` of
`\mathcal{V}_s`. -/
theorem sphereRhs_eq_neg_sphereTangentProj_grad (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    κ • sphereTangentProj (x i) (sphereMean x) =
      -sphereTangentProj (x i) (-κ • sphereMean x) := by
  rw [sphereTangentProj_def, sphereTangentProj_def, inner_smul_right, neg_smul, smul_sub,
    smul_smul, neg_sub, sub_neg_eq_add]
  simp only [neg_mul, neg_smul, sub_eq_add_neg, add_comm]

/-- Energy dissipation identity along any unit-sphere solution of `(B-6)`:
`\frac{d}{dt} \mathcal{V}_s(x(t)) = -\sum_{i=1}^N ‖\kappa \mathbb{P}_{x_i}^\perp x_c‖^2`. -/
theorem hasDerivAt_spherePotential_along_sol [NeZero N] {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ 0) κ x) (hx₀ : ∀ i, ‖x i 0‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ spherePotential κ (fun i ↦ x i s))
      (-∑ i : Fin N, ‖κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))‖ ^ 2) t := by
  obtain ⟨_, hx_deriv⟩ := isContinuousLoheSphereSol_iff.1 hx
  have hx_pi : HasDerivAt (fun s i ↦ x i s)
      (fun i ↦ κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) t :=
    hasDerivAt_pi.2 fun i ↦ by simpa using hx_deriv i t ht
  refine ((hasFDerivAt_spherePotential κ (fun i ↦ x i t)).comp_hasDerivAt
    t hx_pi).congr_deriv ?_
  rw [spherePotentialGradCLM_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm1 : ‖x i t‖ = 1 := hx.norm_eq_one (fun _ ↦ by simp) hx₀ i ht.le
  set m := sphereMean (fun k ↦ x k t)
  set p := sphereTangentProj (x i t) m
  have htan : inner ℝ (x i t) p = 0 := (sphereTangentProj_orthogonal_proj hnorm1 m).1
  have hmp : inner ℝ p p = inner ℝ m p := by
    have hpdef : p = m - inner ℝ (x i t) m • x i t := sphereTangentProj_def (x i t) m
    conv_lhs => rw [hpdef]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, ← hpdef, htan, mul_zero, sub_zero]
  rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real, hmp]
  ring

/-- **Proposition 2.8(i)** (`\label{P2.5}`, dissipation & stationarity when `\kappa > 0`): along
`(B-6)` with `\kappa > 0`, `\mathcal{V}_s(x(t))` dissipates at rate
`-\sum_i ‖\kappa \mathbb{P}_{x_i}^\perp x_c‖^2 \le 0`, vanishing iff every particle is tangent-
stationary (`\mathbb{P}_{x_i(t)}^\perp x_c(t) = 0`). -/
theorem sphereGradientFlow_dissipation [NeZero N] {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ 0) κ x) (hx₀ : ∀ i, ‖x i 0‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ spherePotential κ (fun i ↦ x i s))
        (-∑ i : Fin N, ‖κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))‖ ^ 2) t ∧
      (-∑ i : Fin N, ‖κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))‖ ^ 2 = 0 ↔
        ∀ i : Fin N, sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t)) = 0) := by
  refine ⟨hasDerivAt_spherePotential_along_sol hx hx₀ ht, ?_⟩
  rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall_congr' fun i ↦ by simp [hκ.ne']

/-- The complex sum `\sum_{i,j} \mathrm{tr}(U_iᴴ U_j)` in `(258)` is purely real
(`\mathrm{Im} = 0`). -/
theorem im_sum_trace_conjTranspose_mul_eq_zero (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, ((U i)ᴴ * U j).trace).im = 0 := by
  set S : ℂ := ∑ i : Fin N, ∑ j : Fin N, ((U i)ᴴ * U j).trace
  have hconj : star S = S := by
    dsimp only [S]; rw [star_sum]
    conv_lhs =>
      arg 2; ext i; rw [star_sum]; arg 2; ext j
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    exact Finset.sum_comm
  have him := congr_arg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him; linarith

/-- Identity `R_m^2 = ‖U_c‖_F^2` between `matrixOrderParamSq` and the squared Frobenius norm of
`matrixMean`. -/
theorem matrixOrderParamSq_eq_frobNorm_matrixMean_sq (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matrixOrderParamSq U = frobNorm (matrixMean U) ^ 2 := by
  rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, matrixMean_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, show star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ by simp, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  rw [show ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    smul_eq_mul, Complex.re_ofReal_mul]
  simp [matrixOrderParamSq_def, Complex.re_sum]

open scoped Matrix.Norms.Frobenius in
private noncomputable def frobInnerCLM (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (Aᴴ * B).trace.re
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r B ↦ by
        simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
        change ((r : ℂ) * (Aᴴ * B).trace).re = r * (Aᴴ * B).trace.re; simp }
    ((d : ℝ) * ‖A‖) fun B ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖(Aᴴ * B).trace.re‖ = |(Aᴴ * B).trace.re| := Real.norm_eq_abs _
        _ ≤ ‖(Aᴴ * B).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ a : Fin d, ‖(Aᴴ * B) a a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin d, ‖Aᴴ * B‖ :=
            Finset.sum_le_sum fun a _ ↦ Matrix.norm_apply_le_frobenius_norm (Aᴴ * B) a a
        _ = (d : ℝ) * ‖Aᴴ * B‖ := by simp
        _ ≤ (d : ℝ) * (‖Aᴴ‖ * ‖B‖) :=
            mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul Aᴴ B) (Nat.cast_nonneg d)
        _ = (d : ℝ) * ‖A‖ * ‖B‖ := by rw [Matrix.frobenius_norm_conjTranspose, mul_assoc]

private lemma frobInnerCLM_apply (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInnerCLM A B = (Aᴴ * B).trace.re := rfl

open scoped Matrix.Norms.Frobenius in
/-- Differential `D \mathcal{V}_m(U)` as a continuous `ℝ`-linear functional on
`Fin N → Matrix (Fin d) (Fin d) ℂ` under the Frobenius norm. -/
noncomputable def matrixPotentialGradCLM (κ : ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (Fin N → Matrix (Fin d) (Fin d) ℂ) →L[ℝ] ℝ :=
  ∑ i : Fin N, (frobInnerCLM (-(κ : ℂ) • matrixMean U)).comp (ContinuousLinearMap.proj i)

open scoped Matrix.Norms.Frobenius in
@[simp]
theorem matrixPotentialGradCLM_apply (κ : ℝ) (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matrixPotentialGradCLM κ U V =
      ∑ i : Fin N, ((-(κ : ℂ) • matrixMean U)ᴴ * V i).trace.re := by
  simp only [matrixPotentialGradCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, frobInnerCLM_apply]

/-- Fréchet derivative witness for `matrixPotential κ` in the Frobenius norm topology. -/
theorem hasFDerivAt_matrixPotential [NeZero N] (κ : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    HasFDerivAt (matrixPotential κ) (matrixPotentialGradCLM κ U) U := by
  open scoped Matrix.Norms.Frobenius in
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm_add : ∀ W : Fin N → Matrix (Fin d) (Fin d) ℂ,
      matrixMean (U + W) = matrixMean U + matrixMean W := fun W ↦ by
    simp only [matrixMean_def, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  have hsq_add : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + 2 * (Aᴴ * B).trace.re + frobNorm B ^ 2 := fun A B ↦ by
    have hc : (Bᴴ * A).trace = star ((Aᴴ * B).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    simp only [frobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re, hc, Complex.star_def,
      Complex.conj_re]; ring
  have hgrad_eq : ∀ W : Fin N → Matrix (Fin d) (Fin d) ℂ,
      matrixPotentialGradCLM κ U W = -κ * (N : ℝ) * ((matrixMean U)ᴴ * matrixMean W).trace.re := by
    intro W; rw [matrixPotentialGradCLM_apply]
    have h1 : (∑ i : Fin N, ((-(κ : ℂ) • matrixMean U)ᴴ * W i).trace.re) =
        -κ * ∑ i : Fin N, ((matrixMean U)ᴴ * W i).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, star_neg, show star (κ : ℂ) = (κ : ℂ) by simp, neg_smul,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul]
      change (-((κ : ℂ) * ((matrixMean U)ᴴ * W i).trace)).re = _; simp
    have h2 : ((matrixMean U)ᴴ * matrixMean W).trace.re =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ((matrixMean U)ᴴ * W i).trace.re := by
      rw [matrixMean_def W, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
      simp [Complex.re_sum]
    rw [h1, h2]; field_simp [hN]
  have hm_norm : ∀ W : Fin N → Matrix (Fin d) (Fin d) ℂ, frobNorm (matrixMean W) ≤ ‖W‖ := fun W ↦ by
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
    rw [matrixMean_def W, frobNorm_smul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * frobNorm (∑ j : Fin N, W j)
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, frobNorm (W j) :=
            mul_le_mul_of_nonneg_left (frobNorm_sum_le _ _) (inv_nonneg.2 hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ‖W‖ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ by rw [frobNorm_eq_norm]; exact norm_le_pi_norm W j)
          (inv_nonneg.2 hN_pos.le)
      _ = ‖W‖ := by simp [hN]
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  let K : ℝ := |-(κ / 2) * (N : ℝ)| + 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin N → Matrix (Fin d) (Fin d) ℂ)
      (div_pos hc hK_pos)] with W hW
  rw [mem_ball_zero_iff] at hW
  have hsub : matrixPotential κ (U + W) - matrixPotential κ U - matrixPotentialGradCLM κ U W =
      -(κ / 2) * (N : ℝ) * frobNorm (matrixMean W) ^ 2 := by
    simp only [matrixPotential_def, matrixOrderParamSq_eq_frobNorm_matrixMean_sq, hm_add W,
      hsq_add, hgrad_eq]; ring
  change ‖matrixPotential κ (U + W) - matrixPotential κ U - matrixPotentialGradCLM κ U W‖ ≤ c * ‖W‖
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_sq]
  calc |-(κ / 2) * (N : ℝ)| * frobNorm (matrixMean W) ^ 2
      ≤ K * ‖W‖ ^ 2 := mul_le_mul (by dsimp [K]; linarith)
          (pow_le_pow_left₀ (frobNorm_nonneg _) (hm_norm W) 2) (sq_nonneg _) hK_pos.le
    _ = (K * ‖W‖) * ‖W‖ := by ring
    _ ≤ c * ‖W‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK_pos).1 hW).le (norm_nonneg W)

/-- Directional derivative of `matrixPotential κ` along perturbation `V`. -/
theorem hasDerivAt_matrixPotential_line [NeZero N] (κ : ℝ)
    (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt (fun s : ℝ ↦ matrixPotential κ (U + s • V))
      (∑ i : Fin N, ((-(κ : ℂ) • matrixMean U)ᴴ * V i).trace.re) 0 := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : HasDerivAt (fun s : ℝ ↦ U + s • V) V 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add U |>.congr_deriv (one_smul ℝ V)
  have hf : HasFDerivAt (matrixPotential κ) (matrixPotentialGradCLM κ U) (U + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_matrixPotential κ U
  exact (hf.comp_hasDerivAt 0 h1).congr_deriv (matrixPotentialGradCLM_apply κ U V)

/-- Fréchet derivative of `matrixPotential κ` at `U` (`\mathbf{U}(d)^N` Frobenius norm):
`D \mathcal{V}_m(U)(V) = \sum_{i=1}^N \mathrm{Re}\,\mathrm{tr}((-\kappa U_c)ᴴ V_i)`. -/
theorem fderiv_matrixPotential_apply [NeZero N] (κ : ℝ)
    (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    DifferentiableAt ℝ (matrixPotential κ) U ∧
      fderiv ℝ (matrixPotential κ) U V =
        ∑ i : Fin N, ((-(κ : ℂ) • matrixMean U)ᴴ * V i).trace.re := by
  open scoped Matrix.Norms.Frobenius in
  have hf := hasFDerivAt_matrixPotential κ U
  exact ⟨hf.differentiableAt, by rw [hf.fderiv, matrixPotentialGradCLM_apply]⟩

/-- Orthogonal projection properties of `unitaryTangentProj U` onto
`T_U \mathbf{U}(d) = \{Z \mid Zᴴ U + Uᴴ Z = 0\}` wrt the real Frobenius inner product
`\mathrm{Re}\,\mathrm{tr}(Aᴴ B)` when `U \in \mathbf{U}(d)`. -/
theorem unitaryTangentProj_orthogonal_proj {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (unitaryTangentProj U Y)ᴴ * U + Uᴴ * unitaryTangentProj U Y = 0 ∧
      (∀ Z : Matrix (Fin d) (Fin d) ℂ, Zᴴ * U + Uᴴ * Z = 0 → unitaryTangentProj U Z = Z) ∧
      ∀ Z : Matrix (Fin d) (Fin d) ℂ, Zᴴ * U + Uᴴ * Z = 0 →
        ((Y - unitaryTangentProj U Y)ᴴ * Z).trace.re = 0 := by
  have hUU1 : Uᴴ * U = 1 := hU.1
  have hUU2 : U * Uᴴ = 1 := hU.2
  have h2star : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  refine ⟨?_, fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
  · rw [unitaryTangentProj_def, Matrix.conjTranspose_smul, h2star, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hUU1, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hUU1, Matrix.one_mul,
      show Yᴴ * U - Uᴴ * Y + (Uᴴ * Y - Yᴴ * U) = 0 by abel, smul_zero]
  · rw [unitaryTangentProj_def, Matrix.mul_assoc U Zᴴ U, eq_neg_of_add_eq_zero_left hZ,
      Matrix.mul_neg, ← Matrix.mul_assoc, hUU2, Matrix.one_mul, sub_neg_eq_add, ← two_smul ℂ Z,
      smul_smul]
    norm_num
  · have hres : Y - unitaryTangentProj U Y = ((2 : ℂ)⁻¹) • (Y + U * Yᴴ * U) := by
      rw [unitaryTangentProj_def]; ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    set w : ℂ := ((Y - unitaryTangentProj U Y)ᴴ * Z).trace
    have hw_skew : star w = -w := by
      dsimp [w]; rw [hres, Matrix.conjTranspose_smul, h2star, Matrix.smul_mul, Matrix.trace_smul]
      change star ((2 : ℂ)⁻¹ * ((Y + U * Yᴴ * U)ᴴ * Z).trace) =
        -((2 : ℂ)⁻¹ * ((Y + U * Yᴴ * U)ᴴ * Z).trace)
      rw [star_mul', h2star, ← mul_neg]; congr 1
      have hZ1 : Zᴴ = -Uᴴ * Z * Uᴴ := by
        calc Zᴴ = (Zᴴ * U) * Uᴴ := by rw [Matrix.mul_assoc, hUU2, Matrix.mul_one]
          _ = -(Uᴴ * Z) * Uᴴ := by rw [eq_neg_of_add_eq_zero_left hZ]
          _ = -Uᴴ * Z * Uᴴ := by simp
      have hterm1 : (Zᴴ * Y).trace = -(Uᴴ * Y * Uᴴ * Z).trace := by
        rw [hZ1, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]; congr 1
        simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᴴ * Z) (Uᴴ * Y)
      have hterm2 : (Zᴴ * (U * Yᴴ * U)).trace = -(Yᴴ * Z).trace := by
        rw [hZ1]; simp only [Matrix.neg_mul, Matrix.trace_neg]; congr 1
        have h1 : Uᴴ * Z * Uᴴ * (U * Yᴴ * U) = (Uᴴ * Z * Yᴴ) * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU1, Matrix.one_mul]
        rw [h1, Matrix.trace_mul_comm (Uᴴ * Z * Yᴴ) U, ← Matrix.mul_assoc U (Uᴴ * Z),
          ← Matrix.mul_assoc U Uᴴ Z, hUU2, Matrix.one_mul, Matrix.trace_mul_comm]
      have hleft : star (((Y + U * Yᴴ * U)ᴴ * Z).trace) =
          (Zᴴ * Y).trace + (Zᴴ * (U * Yᴴ * U)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.trace_add]
      have hright : (((Y + U * Yᴴ * U)ᴴ * Z).trace) =
          (Yᴴ * Z).trace + (Uᴴ * Y * Uᴴ * Z).trace := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.trace_add]
        simp only [Matrix.mul_assoc]
      rw [hleft, hright, hterm1, hterm2]; ring
    have hre := congr_arg Complex.re hw_skew
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith

/-- **Proposition 2.5(i)** (`\label{P2.3}`, gradient vector-field identity): for
`U_i \in \mathbf{U}(d)`, the right-hand side of `(B-4)` equals the negative tangential projection
of `-\kappa U_c`. -/
theorem matrixRhs_eq_neg_unitaryTangentProj_grad (κ : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) {i : Fin N}
    (hU : U i ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (κ : ℂ) • skewCoupling U i * U i = -unitaryTangentProj (U i) (-(κ : ℂ) • matrixMean U) := by
  have hU1 : (U i)ᴴ * U i = 1 := hU.1
  rw [skewCoupling_def, unitaryTangentProj_def, Matrix.conjTranspose_smul, star_neg,
    show star (κ : ℂ) = (κ : ℂ) by simp, neg_smul, neg_smul, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.mul_assoc (matrixMean U), hU1, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]
  ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    smul_eq_mul]; ring

/-- Energy dissipation identity along any unitary solution of `(B-4)`:
`\frac{d}{dt} \mathcal{V}_m(U(t)) = -\sum_{i=1}^N ‖\kappa \Delta_i(U(t)) U_i(t)‖_F^2`. -/
theorem hasDerivAt_matrixPotential_along_sol [NeZero N] {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ matrixPotential κ (fun i ↦ U i s))
      (-∑ i : Fin N, frobNorm ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) ^ 2) t := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  have hU_pi : HasDerivAt (fun s i ↦ U i s)
      (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) t :=
    hasDerivAt_pi.2 fun i ↦ (hU_deriv i t ht).congr_deriv (by rw [smul_zero, zero_add])
  refine ((hasFDerivAt_matrixPotential κ (fun i ↦ U i t)).comp_hasDerivAt t hU_pi).congr_deriv ?_
  change matrixPotentialGradCLM κ (fun i ↦ U i t)
      (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) = _
  rw [matrixPotentialGradCLM_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hunit : U i t ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    hU.mem_unitaryGroup (fun _ ↦ Matrix.isHermitian_zero) hU₀ i ht.le
  set Y := -(κ : ℂ) • matrixMean (fun k ↦ U k t)
  set Z := unitaryTangentProj (U i t) Y
  rw [matrixRhs_eq_neg_unitaryTangentProj_grad κ (fun k ↦ U k t) hunit, Matrix.mul_neg,
    Matrix.trace_neg, Complex.neg_re, frobNorm_neg, frobNorm_sq_eq_re_trace_conjTranspose_mul]
  congr 1
  have horth := (unitaryTangentProj_orthogonal_proj hunit Y).2.2 Z
    (unitaryTangentProj_orthogonal_proj hunit Y).1
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at horth
  linarith

/-- **Proposition 2.5(i)** (`\label{P2.3}`, dissipation & stationarity when `\kappa > 0`): along
`(B-4)` with `\kappa > 0`, `\mathcal{V}_m(U(t))` dissipates at rate
`-\sum_i ‖\kappa \Delta_i(U(t)) U_i(t)‖_F^2 \le 0`, vanishing iff `\Delta_i(U(t)) = 0` for all `i`.
-/
theorem matrixGradientFlow_dissipation [NeZero N] {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ matrixPotential κ (fun i ↦ U i s))
        (-∑ i : Fin N, frobNorm ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) ^ 2) t ∧
      (-∑ i : Fin N, frobNorm ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) ^ 2 = 0 ↔
        ∀ i : Fin N, skewCoupling (fun k ↦ U k t) i = 0) := by
  refine ⟨hasDerivAt_matrixPotential_along_sol hU hU₀ ht, ?_⟩
  rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun i ↦ ?_
  have hunit : U i t ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    hU.mem_unitaryGroup (fun _ ↦ Matrix.isHermitian_zero) hU₀ i ht.le
  have hU2 : U i t * (U i t)ᴴ = 1 := hunit.2
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, frobNorm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, smul_zero, Matrix.zero_mul]⟩
  have hmul := congr_arg (· * (U i t)ᴴ) h0
  rw [Matrix.zero_mul, Matrix.mul_assoc, hU2, Matrix.mul_one, smul_eq_zero] at hmul
  exact hmul.resolve_left (Complex.ofReal_ne_zero.2 hκ.ne')

end GradientFlowStructure

end Papers.arxiv_2110_12366
