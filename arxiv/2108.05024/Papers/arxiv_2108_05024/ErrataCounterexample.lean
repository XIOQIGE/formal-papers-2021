module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05024.DifferentiableGS
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Counterexample to Un-Repaired Proposition 2.3(ii) (`r = 2`)

Explicit counterexample on `AddCircle (200 : ℝ)` (with `flatAddCircleMetric 200`) refuting
un-repaired Proposition 2.3(ii) (`RC21.tex:241-245`) in Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`) for `r = 2`.
-/

@[expose] public section
namespace Papers.arxiv_2108_05024
open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff Manifold NNReal

/-- Flat Riemannian metric on `AddCircle p` (`p > 0`), descended from `ℝ`. -/
noncomputable def flatAddCircleMetric (p : ℝ) [Fact (0 < p)] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : AddCircle p ↦ TangentSpace 𝓘(ℝ) x) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).descend
    (AddCircle.isLocalDiffeomorph_coe p (∞ + 1)) QuotientAddGroup.mk_surjective
    fun x x' v w v' w' _ hv hw ↦ by
      simp only [AddCircle.mfderiv_coe, Bundle.ContMDiffRiemannianMetric.ofLE_inner] at hv hw ⊢
      exact congrArg₂ (inner ℝ) (show tangentSpaceCastModel 𝓘(ℝ) x v = _ from hv)
        (show tangentSpaceCastModel 𝓘(ℝ) x w = _ from hw)

/-- Under `flatAddCircleMetric p`, the inner product of `v, w` equals `v * w`. -/
theorem flatAddCircleMetric_inner (p : ℝ) [Fact (0 < p)] (x : AddCircle p)
    (v w : TangentSpace 𝓘(ℝ) x) : (flatAddCircleMetric p).inner x v w =
      tangentSpaceCastModel 𝓘(ℝ) x v * tangentSpaceCastModel 𝓘(ℝ) x w := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x; subst ht
  let lift (u : TangentSpace 𝓘(ℝ) (t : AddCircle p)) : TangentSpace 𝓘(ℝ) t :=
    (tangentSpaceCastModel 𝓘(ℝ) t).symm (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle p) u)
  have h := ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).descend_inner_mfderiv
    (AddCircle.isLocalDiffeomorph_coe p (∞ + 1)) QuotientAddGroup.mk_surjective
    (fun x x' v w v' w' _ hv hw ↦ by
      simp only [AddCircle.mfderiv_coe, Bundle.ContMDiffRiemannianMetric.ofLE_inner] at hv hw ⊢
      exact congrArg₂ (inner ℝ) (show tangentSpaceCastModel 𝓘(ℝ) x v = _ from hv)
        (show tangentSpaceCastModel 𝓘(ℝ) x w = _ from hw)) t (lift v) (lift w)
  rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t (lift v) = v by
      rw [AddCircle.mfderiv_coe]; rfl,
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t (lift w) = w by
      rw [AddCircle.mfderiv_coe]; rfl] at h
  exact h.trans (by rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]; exact Real.inner_apply _ _)

/-- Under `flatAddCircleMetric p`, the Riemannian tangent norm of `v` equals `|v|`. -/
theorem riemannianTangentNorm_flatAddCircleMetric (p : ℝ) [Fact (0 < p)] (x : AddCircle p)
    (v : TangentSpace 𝓘(ℝ) x) :
    riemannianTangentNorm (flatAddCircleMetric p) x v = |tangentSpaceCastModel 𝓘(ℝ) x v| := by
  rw [riemannianTangentNorm_def, flatAddCircleMetric_inner, ← sq, Real.sqrt_sq_eq_abs]

section Counterexample
local instance instFactPos200Counter : Fact (0 < (200 : ℝ)) := ⟨by norm_num⟩

/-- Lift to `ℝ` of `\phi^{-1}` on `AddCircle (200 : ℝ)`. -/
noncomputable def counterPsi (t : ℝ) : ℝ := t + (3 / 10) * (200 / Real.pi) *
  (2 * Real.sin (2 * Real.pi * t / 200) + (1 / 4) * Real.sin (4 * Real.pi * t / 200))

/-- Closed-form derivative `1/10 + (12/5) \cos^4(\pi t / 200)` of `counterPsi`. -/
noncomputable def counterPsiDeriv (t : ℝ) : ℝ :=
  1 / 10 + (12 / 5) * (Real.cos (Real.pi * t / 200)) ^ 4

/-- `counterPsi` has derivative `counterPsiDeriv t` at every `t : ℝ`. -/
theorem hasDerivAt_counterPsi (t : ℝ) : HasDerivAt counterPsi (counterPsiDeriv t) t := by
  refine ((hasDerivAt_id' t).add
    (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).div_const 200).sin.const_mul 2).add
      ((((hasDerivAt_id' t).const_mul (4 * Real.pi)).div_const 200).sin.const_mul (1 / 4))
    |>.const_mul ((3 / 10) * (200 / Real.pi)))).congr_deriv ?_
  dsimp only [counterPsiDeriv]; set θ := Real.pi * t / 200
  have hpi := Real.pi_ne_zero; have hc2 := Real.cos_two_mul θ
  rw [show 2 * Real.pi * t / 200 = 2 * θ by dsimp [θ]; ring, show 4 * Real.pi * t / 200 =
    2 * (2 * θ) by dsimp [θ]; ring, Real.cos_two_mul (2 * θ), hc2]; field_simp; ring

/-- Lower bound `1/10 \le counterPsiDeriv t`. -/
theorem one_tenth_le_counterPsiDeriv (t : ℝ) : 1 / 10 ≤ counterPsiDeriv t :=
  le_add_of_nonneg_right (by positivity)

/-- Upper bound `counterPsiDeriv t \le 5/2`. -/
theorem counterPsiDeriv_le (t : ℝ) : counterPsiDeriv t ≤ 5 / 2 := by
  dsimp only [counterPsiDeriv]
  nlinarith [Real.cos_sq_le_one (Real.pi * t / 200), sq_nonneg (Real.cos (Real.pi * t / 200))]

/-- `counterPsi 0 = 0`. -/
@[simp] theorem counterPsi_zero : counterPsi 0 = 0 := by simp [counterPsi]

/-- Periodicity of `counterPsi` modulo `200`. -/
theorem counterPsi_add_period (t : ℝ) : counterPsi (t + 200) = counterPsi t + 200 := by
  dsimp only [counterPsi]; rw [show 2 * Real.pi * (t + 200) / 200 =
    2 * Real.pi * t / 200 + 2 * Real.pi by ring, show 4 * Real.pi * (t + 200) / 200 =
    4 * Real.pi * t / 200 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
    Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi]; ring

/-- `counterPsi` is strictly increasing on `ℝ`. -/
theorem counterPsi_strictMono : StrictMono counterPsi := strictMono_of_deriv_pos fun t ↦
  (hasDerivAt_counterPsi t).deriv ▸ lt_of_lt_of_le (by norm_num) (one_tenth_le_counterPsiDeriv t)

/-- `counterPsi` is `C^\infty` on `ℝ`. -/
theorem contDiff_counterPsi {n : ℕ∞ω} : ContDiff ℝ n counterPsi :=
  contDiff_id.add (contDiff_const.mul ((contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul contDiff_id).div_const 200))).add (contDiff_const.mul
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 200)))))

/-- `counterPsi` is surjective onto `ℝ`. -/
theorem counterPsi_surjective : Function.Surjective counterPsi := fun y ↦ by
  have h0 : 0 ≤ (3 / 10 : ℝ) * (200 / Real.pi) := by positivity [Real.pi_pos]
  have h1 : (3 / 10 : ℝ) * (200 / Real.pi) ≤ 30 := by
    have : (200 / Real.pi : ℝ) ≤ 100 :=
      div_le_of_le_mul₀ Real.pi_pos.le (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have hbd (t : ℝ) : t - 100 ≤ counterPsi t ∧ counterPsi t ≤ t + 100 := by
    have := Real.abs_sin_le_one (2 * Real.pi * t / 200)
    have := Real.abs_sin_le_one (4 * Real.pi * t / 200)
    rw [abs_le] at *; dsimp only [counterPsi]; constructor <;> nlinarith
  exact (intermediate_value_Icc (by linarith : y - 100 ≤ y + 100) (contDiff_counterPsi
    (n := 0)).continuous.continuousOn ⟨(hbd _).2.trans (by linarith),
    (by linarith : y ≤ (y + 100) - 100).trans (hbd _).1⟩).imp fun _ ht ↦ ht.2

/-- Smooth global inverse of `counterPsi`. -/
noncomputable def counterPsiInv (y : ℝ) : ℝ :=
  (counterPsi_strictMono.orderIsoOfSurjective counterPsi counterPsi_surjective).symm y

/-- Right-inverse identity for `counterPsiInv`. -/
@[simp] theorem counterPsi_counterPsiInv (y : ℝ) : counterPsi (counterPsiInv y) = y :=
  counterPsi_strictMono.orderIsoOfSurjective_self_symm_apply _ _ y

/-- Left-inverse identity for `counterPsiInv`. -/
@[simp] theorem counterPsiInv_counterPsi (x : ℝ) : counterPsiInv (counterPsi x) = x :=
  counterPsi_strictMono.orderIsoOfSurjective_symm_apply_self _ _ x

/-- Periodicity of `counterPsiInv` modulo `200`. -/
theorem counterPsiInv_add_period (t : ℝ) : counterPsiInv (t + 200) = counterPsiInv t + 200 :=
  counterPsi_strictMono.injective
    (by rw [counterPsi_counterPsiInv, counterPsi_add_period, counterPsi_counterPsiInv])

/-- `counterPsiInv` is `C^\infty` on `ℝ`. -/
theorem contDiff_counterPsiInv {n : ℕ∞ω} : ContDiff ℝ n counterPsiInv :=
  (counterPsi_strictMono.orderIsoOfSurjective counterPsi
    counterPsi_surjective).toHomeomorph.contDiff_symm_deriv
    (fun x ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (one_tenth_le_counterPsiDeriv x)))
    hasDerivAt_counterPsi contDiff_counterPsi

/-- `C^2` diffeomorphism `\phi` of `AddCircle (200 : ℝ)` with inverse lifting `counterPsi`. -/
noncomputable def counterDiffeo :
    AddCircle (200 : ℝ) ≃ₘ^(2 : ℕ∞ω)⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (200 : ℝ) where
  toFun := Function.Periodic.lift (f := fun t : ℝ ↦ ((counterPsiInv t : ℝ) : AddCircle (200 : ℝ)))
    fun t ↦ by dsimp only; rw [counterPsiInv_add_period, AddCircle.coe_add_period]
  invFun := Function.Periodic.lift (f := fun t : ℝ ↦ ((counterPsi t : ℝ) : AddCircle (200 : ℝ)))
    fun t ↦ by dsimp only; rw [counterPsi_add_period, AddCircle.coe_add_period]
  left_inv x := QuotientAddGroup.induction_on x fun t ↦
    congrArg QuotientAddGroup.mk (counterPsi_counterPsiInv t)
  right_inv x := QuotientAddGroup.induction_on x fun t ↦
    congrArg QuotientAddGroup.mk (counterPsiInv_counterPsi t)
  contMDiff_toFun := AddCircle.contMDiff_of_comp_coe_eq rfl contDiff_counterPsiInv
  contMDiff_invFun := AddCircle.contMDiff_of_comp_coe_eq rfl contDiff_counterPsi

/-- Evaluation of `counterDiffeo.symm` on `(t : AddCircle (200 : ℝ))`. -/
@[simp] theorem counterDiffeo_symm_coe (t : ℝ) :
    counterDiffeo.symm (t : AddCircle (200 : ℝ)) = (counterPsi t : AddCircle (200 : ℝ)) := rfl

/-- Evaluation of `counterDiffeo` on `(t : AddCircle (200 : ℝ))`. -/
@[simp] theorem counterDiffeo_coe (t : ℝ) :
    counterDiffeo (t : AddCircle (200 : ℝ)) = (counterPsiInv t : AddCircle (200 : ℝ)) := rfl

/-- Smooth observation `\omega(t) = 1 - \cos(2\pi t / 200)` on `AddCircle (200 : ℝ)`. -/
noncomputable def counterOmega : AddCircle (200 : ℝ) → ℝ :=
  Function.Periodic.lift (f := fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t / 200)) fun t ↦ by
    dsimp only; rw [show 2 * Real.pi * (t + 200) / 200 =
      2 * Real.pi * t / 200 + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Evaluation of `counterOmega` on `(t : AddCircle (200 : ℝ))`. -/
@[simp] theorem counterOmega_coe (t : ℝ) :
    counterOmega (t : AddCircle (200 : ℝ)) = 1 - Real.cos (2 * Real.pi * t / 200) := rfl

private theorem contDiff_counterOmega_coe {n : ℕ∞ω} :
    ContDiff ℝ n (fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t / 200)) :=
  contDiff_const.sub (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 200))

/-- `counterOmega` is `C^\infty` on `AddCircle (200 : ℝ)`. -/
theorem contMDiff_counterOmega {n : ℕ∞ω} : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n counterOmega := by
  rw [← (AddCircle.isLocalDiffeomorph_coe 200 n).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  exact contDiff_counterOmega_coe.contMDiff

/-- `counterOmega` is everywhere nonnegative. -/
theorem counterOmega_nonneg (x : AddCircle (200 : ℝ)) : 0 ≤ counterOmega x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; exact sub_nonneg.mpr (Real.cos_le_one _)

/-- `counterOmega 0 = 0`. -/
@[simp] theorem counterOmega_zero : counterOmega (0 : AddCircle (200 : ℝ)) = 0 := by
  rw [← AddCircle.coe_zero (200 : ℝ), counterOmega_coe]; simp

private theorem counterOmega_bddAbove :
    BddAbove (Set.range fun m : AddCircle (200 : ℝ) ↦ ‖counterOmega m‖) :=
  ⟨2, by rintro _ ⟨m, rfl⟩; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective m; dsimp only
         rw [counterOmega_coe, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
         linarith [Real.neg_one_le_cos (2 * Real.pi * s / 200)]⟩

/-- Uniform chart second-derivative bound `\|D^2 \omega_0\|_\infty \le (\pi / 100)^2`. -/
theorem norm_iteratedFDerivWithin_two_counterOmega_le (x₀ : AddCircle (200 : ℝ))
    {z₀ : ℝ} (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ) x₀).target) :
    ‖iteratedFDerivWithin ℝ 2 (counterOmega ∘ (extChartAt 𝓘(ℝ) x₀).symm)
      (extChartAt 𝓘(ℝ) x₀).target z₀‖ ≤ (Real.pi / 100) ^ 2 := by
  have heq : Set.EqOn (counterOmega ∘ (extChartAt 𝓘(ℝ) x₀).symm)
      (fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t / 200)) (extChartAt 𝓘(ℝ) x₀).target :=
    fun z hz ↦ by
      change counterOmega ((extChartAt 𝓘(ℝ) x₀).symm z) = _
      rw [AddCircle.extChartAt_symm_apply x₀ hz, counterOmega_coe]
  have hd1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s / 200))
      ((Real.pi / 100) * Real.sin (2 * Real.pi * t / 200)) t :=
    (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).div_const 200).cos).const_sub 1).congr_deriv
      (by ring)
  have hd2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (Real.pi / 100) * Real.sin (2 * Real.pi * s / 200))
      ((Real.pi / 100) ^ 2 * Real.cos (2 * Real.pi * t / 200)) t :=
    (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).div_const 200).sin).const_mul
      (Real.pi / 100)).congr_deriv (by ring)
  rw [iteratedFDerivWithin_congr (𝕜 := ℝ) heq hz₀ 2,
    iteratedFDerivWithin_eq_iteratedFDeriv (n := 2) (uniqueDiffOn_extChartAt_target x₀)
      contDiff_counterOmega_coe.contDiffAt hz₀,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s / 200)) =
      fun t : ℝ ↦ (Real.pi / 100) * Real.sin (2 * Real.pi * t / 200) from
      funext fun t ↦ (hd1 t).deriv,
    (hd2 z₀).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.pi / 100))]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * Real.pi * z₀ / 200))
    (sq_nonneg (Real.pi / 100))).trans_eq (mul_one _)

/-- Scalar connectivity matrix `A = [[1/3]]`. -/
noncomputable def counterA : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 3 : ℝ)]

/-- Unit input vector `C = ![1]`. -/
noncomputable def counterC : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private theorem matrixCLM_counterA : matrixCLM counterA =
    (1 / 3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  rw [show counterA = (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
    ext i j; fin_cases i; fin_cases j; simp [counterA], matrixCLM_smul, matrixCLM_one]

/-- Operator norm of `matrixCLM counterA` equals `1 / 3`. -/
theorem norm_matrixCLM_counterA : ‖matrixCLM counterA‖ = 1 / 3 := by
  rw [matrixCLM_counterA, norm_smul, Real.norm_of_nonneg (by norm_num),
    show (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      ContinuousLinearMap.id ℝ _ from rfl, ContinuousLinearMap.norm_id, mul_one]

/-- Complexified spectral radius of `counterA` is `< 1`. -/
theorem spectralRadius_counterA_lt_one : spectralRadius ℂ (counterA.map Complex.ofRealHom) < 1 := by
  rw [spectralRadius_map_ofReal_eq_gelfandRadius, ENNReal.ofReal_lt_one]
  exact (gelfandRadius_le_norm (matrixCLM counterA)).trans_lt
    (by rw [norm_matrixCLM_counterA]; norm_num)

/-- Supremum Riemannian tangent-map norm of `counterDiffeo.symm` is `≤ 5 / 2`. -/
theorem supTangentMapNorm_counterDiffeo_symm_le :
    supTangentMapNorm (flatAddCircleMetric 200) (counterDiffeo.symm^[1]) ≤ 5 / 2 := by
  rw [Function.iterate_one, supTangentMapNorm_le_iff (flatAddCircleMetric 200)
    (counterDiffeo.symm.contMDiff.of_le (by simp)) (by norm_num)]
  intro m; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective m; rw [pointwiseTangentMapNorm_def]
  let _ : RiemannianBundle (fun x : AddCircle (200 : ℝ) ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨(flatAddCircleMetric 200).toRiemannianMetric⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  simp only [← riemannianTangentNorm_eq_norm (flatAddCircleMetric 200),
    riemannianTangentNorm_flatAddCircleMetric]
  rw [show tangentSpaceCastModel 𝓘(ℝ) _ (mfderiv 𝓘(ℝ) 𝓘(ℝ) counterDiffeo.symm _ v) =
      tangentSpaceCastModel 𝓘(ℝ) _ v * counterPsiDeriv t by
      rw [(AddCircle.hasMFDerivAt_of_comp_coe_eq (funext counterDiffeo_symm_coe)
        (hasDerivAt_counterPsi t).hasFDerivAt).mfderiv]; rfl,
    abs_mul, mul_comm |tangentSpaceCastModel 𝓘(ℝ) _ v|,
    abs_of_nonneg (le_trans (by norm_num) (one_tenth_le_counterPsiDeriv t))]
  exact mul_le_mul_of_nonneg_right (counterPsiDeriv_le t) (abs_nonneg _)

/-- First-order contraction hypothesis `\|A\| \cdot \|T\phi^{-1}\|_\infty < 1` (`k₁ = 1`). -/
theorem norm_matrixCLM_counterA_mul_supTangentMapNorm_lt_one :
    ‖matrixCLM counterA ^ 1‖ *
      supTangentMapNorm (flatAddCircleMetric 200) (counterDiffeo.symm^[1]) < 1 := by
  rw [pow_one, norm_matrixCLM_counterA]; linarith [supTangentMapNorm_counterDiffeo_symm_le]

/-- Explicit derivative formula for `counterPsiDeriv`. -/
theorem hasDerivAt_counterPsiDeriv (t : ℝ) : HasDerivAt counterPsiDeriv
    (-(6 * Real.pi / 125) * (Real.cos (Real.pi * t / 200)) ^ 3 *
      Real.sin (Real.pi * t / 200)) t :=
  ((((((hasDerivAt_id' t).const_mul Real.pi).div_const 200).cos.fun_pow 4).const_mul
    (12 / 5 : ℝ)).const_add (1 / 10 : ℝ)).congr_deriv (by norm_num; ring)

private theorem eventuallyEq_add_const_of_coe_eq (p : ℝ) (hp : 0 < p)
    {f g : ℝ → ℝ} {z₀ : ℝ} (hf : ContinuousAt f z₀) (hg : ContinuousAt g z₀)
    (hcoe : ∀ᶠ z in 𝓝 z₀, ((f z : ℝ) : AddCircle p) = ((g z : ℝ) : AddCircle p)) :
    ∃ c : ℝ, f =ᶠ[𝓝 z₀] fun z ↦ g z + c := by
  refine ⟨f z₀ - g z₀, ?_⟩
  filter_upwards [hcoe, (hf.sub hg).eventually (Metric.ball_mem_nhds (f z₀ - g z₀) hp)]
    with z hz hzd
  rw [Real.dist_eq] at hzd; change |(f z - g z) - (f z₀ - g z₀)| < p at hzd
  have hzm : ((f z - g z) - (f z₀ - g z₀) : ℝ) ∈ AddSubgroup.zmultiples p := by
    rw [← QuotientAddGroup.eq_zero_iff, AddCircle.coe_sub, AddCircle.coe_sub, hz, sub_self]
    simp [hcoe.self_of_nhds]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hzm
  rw [← hk, zsmul_eq_mul, abs_mul, abs_of_pos hp] at hzd
  have hk_int : |k| < 1 := by exact_mod_cast (mul_lt_iff_lt_one_left hp).mp hzd
  rw [Int.abs_lt_one_iff.mp hk_int, zero_smul] at hk; linarith

/-- Uniform chart second-derivative bound `\|D^2\phi^{-1}\|_\infty \le 6\pi/125`. -/
theorem norm_iteratedFDerivWithin_two_counterDiffeo_symm_le (x₀ : AddCircle (200 : ℝ))
    {z₀ : ℝ} (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ) x₀).target) :
    ‖iteratedFDerivWithin ℝ 2 (extChartAt 𝓘(ℝ) (counterDiffeo.symm ((extChartAt 𝓘(ℝ) x₀).symm z₀)) ∘
      counterDiffeo.symm ∘ (extChartAt 𝓘(ℝ) x₀).symm) (extChartAt 𝓘(ℝ) x₀).target z₀‖ ≤
      6 * Real.pi / 125 := by
  let y₀ := counterDiffeo.symm ((extChartAt 𝓘(ℝ) x₀).symm z₀)
  let Φ (z : ℝ) : ℝ := extChartAt 𝓘(ℝ) y₀ (counterDiffeo.symm ((extChartAt 𝓘(ℝ) x₀).symm z))
  have hsymm : ContinuousAt (fun z ↦ counterDiffeo.symm ((extChartAt 𝓘(ℝ) x₀).symm z)) z₀ :=
    counterDiffeo.symm.continuous.continuousAt.comp ((continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz₀))
  obtain ⟨c, hc⟩ := eventuallyEq_add_const_of_coe_eq (f := Φ) 200 (by norm_num)
    ((continuousAt_extChartAt y₀).comp_of_eq hsymm rfl)
    (contDiff_counterPsi (n := 0)).continuous.continuousAt <| by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz₀, hsymm.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℝ)) y₀).mem_nhds
          (mem_extChartAt_source (I := 𝓘(ℝ)) y₀))] with z hz hzy
      dsimp only [Φ]
      rw [AddCircle.coe_extChartAt_apply y₀ hzy, AddCircle.extChartAt_symm_apply x₀ hz,
        counterDiffeo_symm_coe]
  change ‖iteratedFDerivWithin ℝ 2 Φ (extChartAt 𝓘(ℝ) x₀).target z₀‖ ≤ _
  rw [((hc.filter_mono nhdsWithin_le_nhds) :
      Φ =ᶠ[𝓝[(extChartAt 𝓘(ℝ) x₀).target] z₀] _).iteratedFDerivWithin_eq hc.self_of_nhds 2,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target x₀)
      (contDiff_counterPsi.add contDiff_const).contDiffAt hz₀,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z ↦ counterPsi z + c) = counterPsiDeriv from
      funext fun z ↦ ((hasDerivAt_counterPsi z).add_const c).deriv,
    (hasDerivAt_counterPsiDeriv z₀).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity), abs_pow]
  have hcos : |Real.cos (Real.pi * z₀ / 200)| ^ 3 ≤ 1 := by
    simpa using pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _) (n := 3)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity))
    (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Even the sum of first- and second-order terms multiplied by `\|A\|` is `< 1`. -/
theorem norm_matrixCLM_counterA_mul_second_deriv_lt_one (x₀ : AddCircle (200 : ℝ))
    {z₀ : ℝ} (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ) x₀).target) : ‖matrixCLM counterA ^ 1‖ *
      (supTangentMapNorm (flatAddCircleMetric 200) (counterDiffeo.symm^[1]) +
        ‖iteratedFDerivWithin ℝ 2
          (extChartAt 𝓘(ℝ) (counterDiffeo.symm ((extChartAt 𝓘(ℝ) x₀).symm z₀)) ∘
            counterDiffeo.symm ∘ (extChartAt 𝓘(ℝ) x₀).symm)
          (extChartAt 𝓘(ℝ) x₀).target z₀‖) < 1 := by
  rw [pow_one, norm_matrixCLM_counterA]; linarith [supTangentMapNorm_counterDiffeo_symm_le,
    norm_iteratedFDerivWithin_two_counterDiffeo_symm_le x₀ hz₀, Real.pi_lt_four]

private theorem two_mul_le_counterPsi (x : ℝ) (hx0 : 0 ≤ x) (hx10 : x ≤ 10) :
    2 * x ≤ counterPsi x := by
  have hd : Differentiable ℝ counterPsi := fun t ↦ (hasDerivAt_counterPsi t).differentiableAt
  simpa [counterPsi_zero] using (convex_Icc 0 x).mul_sub_le_image_sub_of_le_deriv (C := 2)
    hd.continuous.continuousOn hd.differentiableOn (fun s hs ↦ by
      have hs' := interior_subset hs
      have hmul : Real.pi * s ≤ 40 := by
        nlinarith [hs'.1, hs'.2.trans hx10, Real.pi_pos, Real.pi_lt_four]
      have h0 : 0 ≤ Real.pi * s / 200 := by positivity [hs'.1, Real.pi_pos]
      have hsq : (Real.pi * s / 200) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
      have hcos : (49 / 50 : ℝ) ≤ Real.cos (Real.pi * s / 200) := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * s / 200)]
      have := pow_le_pow_left₀ (by norm_num) hcos 4
      rw [(hasDerivAt_counterPsi s).deriv]; dsimp only [counterPsiDeriv]; linarith)
    0 (Set.left_mem_Icc.mpr hx0) x (Set.right_mem_Icc.mpr hx0) hx0

/-- Quantitative lower and upper bounds along iterates `counterPsi^[k] t` for small `t > 0`. -/
theorem counterPsi_iterate_bounds (K : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) ((2 / 5 : ℝ) ^ K * 10))
    {k : ℕ} (hk : k ≤ K) : 2 ^ k * t ≤ counterPsi^[k] t ∧
      counterPsi^[k] t ≤ (5 / 2) ^ k * t ∧ (5 / 2) ^ k * t ≤ 10 := by
  induction k with
  | zero =>
    have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (n := K)
    exact ⟨by simp, by simp, by simp; linarith [ht.2]⟩
  | succ k ih =>
    obtain ⟨ih_lo, ih_hi, ih_10⟩ := ih (Nat.le_of_succ_le hk)
    have h0 : 0 ≤ counterPsi^[k] t := le_trans (mul_nonneg (by positivity) ht.1.le) ih_lo
    have hle : counterPsi (counterPsi^[k] t) ≤ (5 / 2) * (counterPsi^[k] t) := by
      simpa [counterPsi_zero] using image_sub_le_mul_sub_of_deriv_le
        (fun s ↦ (hasDerivAt_counterPsi s).differentiableAt)
        (fun y ↦ by rw [(hasDerivAt_counterPsi y).deriv]; exact counterPsiDeriv_le y) h0
    have h1 := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ (5 / 2) ^ (k + 1))
    rw [show (2 / 5 : ℝ) ^ K = (2 / 5) ^ (k + 1) * (2 / 5) ^ (K - (k + 1)) by
      rw [← pow_add, Nat.add_sub_of_le hk]] at h1
    have hc : (5 / 2 : ℝ) ^ (k + 1) * (2 / 5) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    have hr : (2 / 5 : ℝ) ^ (K - (k + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Function.iterate_succ_apply']
    exact ⟨le_trans (by rw [pow_succ']; nlinarith) (two_mul_le_counterPsi _ h0 (ih_hi.trans ih_10)),
      hle.trans (by rw [pow_succ']; nlinarith), by nlinarith⟩

private theorem counterDiffeo_zpow_coe (j : ℕ) (t : ℝ) :
    (counterDiffeo.toEquiv ^ (-(j : ℤ))) (t : AddCircle (200 : ℝ)) =
      ((counterPsi^[j] t : ℝ) : AddCircle (200 : ℝ)) := by
  induction j generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add,
      zpow_neg_one, Equiv.Perm.mul_apply]
    change (counterDiffeo.toEquiv ^ (-(k : ℤ))) (counterDiffeo.symm (t : AddCircle (200 : ℝ))) = _
    rw [counterDiffeo_symm_coe, ih (counterPsi t), Function.iterate_succ_apply]

private theorem linearGS_counterexample_coord_eq (t : ℝ) :
    (linearGS counterA counterC counterDiffeo counterOmega (t : AddCircle (200 : ℝ))) 0 =
      ∑' j : ℕ, counterOmega ((counterDiffeo.toEquiv ^ (-(j : ℤ))) (t : AddCircle (200 : ℝ))) *
        (1 / 3 : ℝ) ^ j ∧ Summable (fun j : ℕ ↦ counterOmega ((counterDiffeo.toEquiv ^ (-(j : ℤ)))
        (t : AddCircle (200 : ℝ))) * (1 / 3 : ℝ) ^ j) := by
  have hsum := linearGS_summable_of_spectralRadius_lt_one counterA counterC counterDiffeo
    counterOmega spectralRadius_counterA_lt_one counterOmega_bddAbove (t : AddCircle (200 : ℝ))
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hc (j : ℕ) : p₀ (counterOmega ((counterDiffeo.toEquiv ^ (-(j : ℤ)))
        (t : AddCircle (200 : ℝ))) • (matrixCLM counterA ^ j) counterC) =
      counterOmega ((counterDiffeo.toEquiv ^ (-(j : ℤ))) (t : AddCircle (200 : ℝ))) *
        (1 / 3 : ℝ) ^ j := by
    change (counterOmega _ • (matrixCLM counterA ^ j) counterC) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul]; simp [matrixCLM_counterA, smul_pow, counterC]
  exact ⟨by rw [linearGS_apply]; exact (p₀.map_tsum hsum).trans (tsum_congr hc),
    (hsum.map p₀ p₀.continuous).congr hc⟩

/-- Quadratic lower bound `(1/5000)(4/3)^K t^2` on `linearGS` for `0 < t \le (2/5)^K 10`. -/
theorem linearGS_counterexample_coord_lower_bound (K : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) ((2 / 5 : ℝ) ^ K * 10)) :
    (1 / 5000 : ℝ) * (4 / 3) ^ K * t ^ 2 ≤
      (linearGS counterA counterC counterDiffeo counterOmega (t : AddCircle (200 : ℝ))) 0 := by
  obtain ⟨hproj, hsum⟩ := linearGS_counterexample_coord_eq t
  obtain ⟨hlo, hhi, h10⟩ := counterPsi_iterate_bounds K ht le_rfl
  set u := counterPsi^[K] t
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (by positivity) ht.1.le) hlo
  have hsin : u / 100 ≤ Real.sin (Real.pi * u / 200) := by
    have := mul_le_mul_of_nonneg_left (hhi.trans h10) Real.pi_pos.le
    have := Real.mul_le_sin (x := Real.pi * u / 200) (by positivity) (by linarith [Real.pi_pos])
    have := Real.pi_ne_zero
    have : 2 / Real.pi * (Real.pi * u / 200) = u / 100 := by field_simp; ring
    linarith
  have hω : u ^ 2 / 5000 ≤ counterOmega (u : AddCircle (200 : ℝ)) := by
    have := pow_le_pow_left₀ (by positivity) hsin 2
    rw [counterOmega_coe, show 2 * Real.pi * u / 200 = 2 * (Real.pi * u / 200) by ring,
      Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * u / 200)]
  have hK := hproj ▸ hsum.le_tsum K fun _ _ ↦ mul_nonneg (counterOmega_nonneg _) (by positivity)
  rw [counterDiffeo_zpow_coe] at hK
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by positivity) ht.1.le) hlo 2) (by norm_num)).trans hω)
    (by positivity)).trans hK)
  rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  simp only [div_pow, one_pow]; ring_nf; rfl

/-- `linearGS counterA counterC counterDiffeo counterOmega` is not `C^2` on `AddCircle 200`. -/
theorem not_contMDiff_two_counterexample :
    ¬ ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (2 : ℕ∞ω)
      (linearGS counterA counterC counterDiffeo counterOmega) := by
  intro hC2
  let h (t : ℝ) : ℝ :=
    (linearGS counterA counterC counterDiffeo counterOmega (t : AddCircle (200 : ℝ))) 0
  have hC2_real : ContDiff ℝ 2 h := contMDiff_iff_contDiff.mp
    ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).contMDiff.comp (hC2.comp (AddCircle.contMDiff_coe 200 2)))
  have hh0 : h 0 = 0 := by
    dsimp only [h]; rw [(linearGS_counterexample_coord_eq 0).1]
    simp_rw [counterDiffeo_zpow_coe, Function.iterate_fixed counterPsi_zero, AddCircle.coe_zero,
      counterOmega_zero, zero_mul, tsum_zero]
  have hh_nn (t : ℝ) : 0 ≤ h t := by
    dsimp only [h]; rw [(linearGS_counterexample_coord_eq t).1]
    exact tsum_nonneg fun _ ↦ mul_nonneg (counterOmega_nonneg _) (by positivity)
  have hd : ContDiff ℝ 1 (deriv h) := hC2_real.deriv'
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hd.continuous_fderiv one_ne_zero).norm.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩)
  have hq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t ≤ M * t ^ 2 := by
    have hd0 : deriv h 0 = 0 := IsLocalMin.deriv_eq_zero
      (Filter.Eventually.of_forall fun s ↦ by rw [hh0]; exact hh_nn s)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.Icc (0 : ℝ) t)
      (fun x _ ↦ hC2_real.differentiable (by simp) x) (fun s hs ↦ by
        have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hd.differentiable one_ne_zero x) (fun x hx ↦ hM ⟨x, hx, rfl⟩)
          (Set.left_mem_Icc.mpr zero_le_one) ⟨hs.1, hs.2.trans ht.2⟩
        rw [hd0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1, norm_deriv_eq_norm_fderiv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hM0))
      (convex_Icc (0 : ℝ) t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [hh0, sub_zero, sub_zero, Real.norm_of_nonneg (hh_nn t), Real.norm_of_nonneg ht.1] at hmv
    nlinarith [hmv]
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 4 / 3)).eventually_gt_atTop (5000 * M)).exists
  let t : ℝ := min 1 ((2 / 5 : ℝ) ^ K * 10)
  have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
  have hcmp := (linearGS_counterexample_coord_lower_bound K ⟨ht0, min_le_right _ _⟩).trans
    (hq t ⟨ht0.le, min_le_left _ _⟩)
  linarith [(mul_le_mul_iff_left₀ (sq_pos_of_pos ht0)).mp hcmp]

/-- **Counterexample to un-repaired Proposition 2.3(ii) (`RC21.tex:241-245`, `r = 2`).** -/
theorem prop_2_3_ii_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (C : EuclideanSpace ℝ (Fin 1))
      (φ : AddCircle (200 : ℝ) ≃ₘ^(2 : ℕ∞ω)⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (200 : ℝ))
      (ω₀ : AddCircle (200 : ℝ) → ℝ) (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ
        (fun x : AddCircle (200 : ℝ) ↦ TangentSpace 𝓘(ℝ) x)) (k₁ k₂ : ℕ),
      CompactSpace (AddCircle (200 : ℝ)) ∧ ConnectedSpace (AddCircle (200 : ℝ)) ∧
      0 < k₁ ∧ 0 < k₂ ∧ spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ∧
      ‖matrixCLM A ^ k₁‖ * supTangentMapNorm g (φ.symm^[k₁]) < 1 ∧
      (∃ B₂ : ℝ, 0 ≤ B₂ ∧ (∀ (x₀ : AddCircle (200 : ℝ)) {z₀ : ℝ},
        z₀ ∈ (extChartAt 𝓘(ℝ) x₀).target → ‖iteratedFDerivWithin ℝ 2
          (extChartAt 𝓘(ℝ) ((φ.symm^[k₂]) ((extChartAt 𝓘(ℝ) x₀).symm z₀)) ∘
            (φ.symm^[k₂]) ∘ (extChartAt 𝓘(ℝ) x₀).symm) (extChartAt 𝓘(ℝ) x₀).target z₀‖ ≤ B₂) ∧
        ‖matrixCLM A ^ k₂‖ * B₂ < 1) ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) (2 : ℕ∞ω) ω₀ ∧
      BddAbove (Set.range fun m : AddCircle (200 : ℝ) ↦ ‖ω₀ m‖) ∧
      BddAbove (Set.range fun m : AddCircle (200 : ℝ) ↦ pointwiseDerivNorm g ω₀ m) ∧
      (∃ M₂ : ℝ, ∀ (x₀ : AddCircle (200 : ℝ)) {z₀ : ℝ},
        z₀ ∈ (extChartAt 𝓘(ℝ) x₀).target →
          ‖iteratedFDerivWithin ℝ 2 (ω₀ ∘ (extChartAt 𝓘(ℝ) x₀).symm)
            (extChartAt 𝓘(ℝ) x₀).target z₀‖ ≤ M₂) ∧
      Continuous (linearGS A C φ ω₀) ∧
      IsGeneralizedSynchronization (linearStateMap A C) φ ω₀ (linearGS A C φ ω₀) ∧
      ¬ ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (2 : ℕ∞ω) (linearGS A C φ ω₀) :=
  have h23i := linearGS_continuous_of_spectralRadius_lt_one counterDiffeo counterA counterC
    counterOmega (contMDiff_counterOmega (n := 2)).continuous counterOmega_bddAbove
    spectralRadius_counterA_lt_one
  ⟨counterA, counterC, counterDiffeo, counterOmega, flatAddCircleMetric 200, 1, 1,
    inferInstance, inferInstance, Nat.zero_lt_one, Nat.zero_lt_one,
    spectralRadius_counterA_lt_one, norm_matrixCLM_counterA_mul_supTangentMapNorm_lt_one,
    ⟨6 * Real.pi / 125, by positivity,
      fun x₀ _ hz₀ ↦ by
        simpa only [Function.iterate_one] using
          norm_iteratedFDerivWithin_two_counterDiffeo_symm_le x₀ hz₀,
      by rw [pow_one, norm_matrixCLM_counterA]; linarith [Real.pi_lt_four]⟩,
    contMDiff_counterOmega, counterOmega_bddAbove,
    (isCompact_range (continuous_pointwiseDerivNorm (flatAddCircleMetric 200)
      ⟨counterOmega, contMDiff_counterOmega (n := 1)⟩)).bddAbove,
    ⟨(Real.pi / 100) ^ 2, fun x₀ _ hz₀ ↦ norm_iteratedFDerivWithin_two_counterOmega_le x₀ hz₀⟩,
    h23i.2.1, h23i.2.2.1, not_contMDiff_two_counterexample⟩

end Counterexample
end Papers.arxiv_2108_05024
