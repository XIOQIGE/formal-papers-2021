module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14166.ProductIntegrator
public import Papers.arxiv_2103_14166.VariationalSchemes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Joint-Hypothesis Non-Vacuity Witnesses (`arXiv:2103.14166`)

Unconditional, non-degenerate joint-hypothesis witness theorems under standard Lean axioms covering
every headline theorem with local predicates across `Papers/arxiv-2103.14166/`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Asymptotics Filter Function Manifold Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Shared Private Helpers -/

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
private abbrev e0Vec : Euc2 := EuclideanSpace.single 0 (1 : ℝ)
private abbrev wahbaM : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
private abbrev discF : Fin 2 → SO3 := ![so3ExplicitUpdate ((1 / 2 : ℝ) • ![1, 0, 0]),
  so3ExplicitUpdate ((27 / 250 : ℝ) • ![1, 0, 0])]
private abbrev discR : Fin 3 → SO3 := ![1, discF 0, discF 0 * discF 1]
private abbrev discDx : Fin 2 → Euc2 := ![(127 / 9 : ℝ) • e0Vec, e0Vec]
private abbrev discXd : Fin 3 → Euc2 := ![0, (127 / 9 : ℝ) • e0Vec, (136 / 9 : ℝ) • e0Vec]
private lemma e0Vec_norm : ‖e0Vec‖ = 1 := by simp [e0Vec, PiLp.norm_single]
private lemma e0Vec_ne : e0Vec ≠ 0 := fun h ↦ by have := congrArg norm h; simp_all
private lemma t123_pos (i : Fin 3) : 0 < (![1, 2, 3] : Fin 3 → ℝ) i := by fin_cases i <;> simp
private lemma t123_ne (k : Fin 2) : (![1, 2, 3] : Fin 3 → ℝ) k.succ -
    (![1, 2, 3] : Fin 3 → ℝ) k.castSucc ≠ 0 := by fin_cases k <;> simp <;> norm_num
private lemma discR_kin : IsDiscreteKinematics discR discF :=
  (isDiscreteKinematics_iff discR discF).mpr fun k ↦ by fin_cases k <;> simp [discR]
private lemma mdiff_toAdd (g : Multiplicative Euc2) : MDifferentiableAt (eucI 2) (eucI 2)
    (Multiplicative.toAdd : Multiplicative Euc2 → Euc2) g := by
  rw [mdifferentiableAt_iff]; exact ⟨continuous_toAdd.continuousAt, (show writtenInExtChartAt
    (eucI 2) (eucI 2) g (Multiplicative.toAdd : Multiplicative Euc2 → Euc2) = id from funext
    fun _ ↦ rfl) ▸ differentiableWithinAt_id⟩
private lemma mdiff_comp_toAdd {φ : Euc2 → ℝ} {g : Multiplicative Euc2}
    (hφ : DifferentiableAt ℝ φ g.toAdd) :
    MDifferentiableAt (eucI 2) 𝓘(ℝ, ℝ) (fun x ↦ φ x.toAdd) g :=
  hφ.mdifferentiableAt.comp g (mdiff_toAdd g)
private lemma hasGrad_euc_coord0 (c b : ℝ) (y : Euc2) : HasGradientAt (fun z : Euc2 ↦
    c + z 0 + b) e0Vec y := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
    0).hasFDerivAt.const_add c).add_const b).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp)
private lemma convexOn_quartic_euc : ConvexOn ℝ Set.univ (fun y : Euc2 ↦ (1 / 4 : ℝ) * ‖y‖ ^ 4) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hp := (convexOn_pow 4).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
    simp only [smul_eq_mul] at hp ⊢; linarith [pow_le_pow_left₀ (norm_nonneg (a • x + b • y)) h1 4]⟩
private lemma hasGradientAt_quartic_euc (y : Euc2) : HasGradientAt (fun z : Euc2 ↦
    (1 / 4 : ℝ) * ‖z‖ ^ 4) (‖y‖ ^ 2 • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt.pow
    2).const_smul (1 / 4 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)).congr_fderiv (ContinuousLinearMap.ext fun v ↦
    by simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]; ring)
private lemma hasDerivAt_inv_smul_e0 {t : ℝ} (ht : 0 < t) : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ • e0Vec)
    (-(t ^ 2)⁻¹ • e0Vec) t := (hasDerivAt_inv ht.ne').smul_const e0Vec
private lemma hasDerivAt_deriv_inv_smul_e0 {t : ℝ} (ht : 0 < t) : HasDerivAt (deriv (fun τ : ℝ ↦
    τ⁻¹ • e0Vec)) ((2 * t ^ (-3 : ℤ)) • e0Vec) t :=
  ((((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).neg).congr_deriv (by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; field_simp [ht.ne']; ring)
    |>.smul_const e0Vec).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact (hasDerivAt_inv_smul_e0 hτ).deriv)
private lemma euc_quartic_ode {t : ℝ} (ht : 0 < t) : deriv (deriv (fun τ : ℝ ↦ τ⁻¹ • e0Vec)) t +
    ((2 + 1) / t) • deriv (fun τ : ℝ ↦ τ⁻¹ • e0Vec) t + ((1 / 4 : ℝ) * 2 ^ 2 *
    t ^ ((2 : ℝ) - 2)) • gradient (fun z : Euc2 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (t⁻¹ • e0Vec) = 0 := by
  rw [(hasDerivAt_inv_smul_e0 ht).deriv, (hasDerivAt_deriv_inv_smul_e0 ht).deriv,
    (hasGradientAt_quartic_euc _).gradient]; simp only [norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr ht.le), e0Vec_norm, mul_one, smul_smul, sub_self, Real.rpow_zero, ← add_smul]
  rw [show (2 : ℝ) * t ^ (-3 : ℤ) + (2 + 1) / t * -(t ^ 2)⁻¹ + 1 / 4 * 2 ^ 2 * (t⁻¹ ^ 2 * t⁻¹) =
    0 by rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; field_simp [ht.ne']; ring,
    zero_smul]
private lemma e1_dot_e1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]
private lemma rotX_coe (θ : ℝ) : (mulInvariantExp (I := so3I) (so3AlgEquiv.symm
    (θ • ![1, 0, 0])) : SO3).1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin θ •
    so3HatMatrix ![1, 0, 0] + (1 - Real.cos θ) • (so3HatMatrix ![1, 0, 0]) ^ 2 := by
  rw [coe_mulInvariantExp_so3AlgEquiv_symm, so3HatMatrix_smul, rodrigues_exp e1_dot_e1 θ]
private lemma rotX_curve_mdiff : ∀ t ∈ Set.Ioi (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) so3I (fun τ ↦
    mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((-(1 / 2 : ℝ) * τ ^ (-(2 : ℝ))) •
    ![1, 0, 0]))) t := fun t ht ↦ by
  simpa only [Function.comp_def, map_smul] using ((_root_.contMDiff_mulInvariantExp_smul
    (I := so3I) (G := SO3) (so3AlgEquiv.symm ![1, 0, 0])).mdifferentiableAt
    (x := -(1 / 2 : ℝ) * t ^ (-(2 : ℝ))) (by simp)).comp t
    (((Real.differentiableAt_rpow_const_of_ne (-(2 : ℝ)) ht.ne').const_mul _).mdifferentiableAt)
private lemma rotX_curve_deriv {t : ℝ} (ht : 0 < t) : deriv (fun τ ↦ (mulInvariantExp (I := so3I)
    (so3AlgEquiv.symm ((-(1 / 2 : ℝ) * τ ^ (-(2 : ℝ))) • ![1, 0, 0])) : SO3).1) t =
    (mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((-(1 / 2 : ℝ) * t ^ (-(2 : ℝ))) •
    ![1, 0, 0])) : SO3).1 * so3HatMatrix ((t ^ (-(3 : ℝ))) • ![1, 0, 0]) := by
  let U := so3HatMatrix ![1, 0, 0]; let θ : ℝ → ℝ := fun τ ↦ -(1 / 2 : ℝ) * τ ^ (-(2 : ℝ))
  have hθ : HasDerivAt θ (t ^ (-(3 : ℝ))) t := ((Real.hasDerivAt_rpow_const (p := -(2 : ℝ))
    (Or.inl ht.ne')).const_mul _).congr_deriv (by rw [show -(2 : ℝ) - 1 = -(3 : ℝ) by ring]; ring)
  have htot := ((hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).fun_add (((Real.hasDerivAt_sin
    (θ t)).comp t hθ).smul_const U)).fun_add (((hasDerivAt_const t (1 : ℝ)).fun_sub
    ((Real.hasDerivAt_cos (θ t)).comp t hθ)).smul_const (U ^ 2))
  dsimp only [Function.comp_def] at htot
  rw [show (fun τ ↦ (mulInvariantExp (I := so3I) (so3AlgEquiv.symm (θ τ • ![1, 0, 0])) : SO3).1) =
    fun τ ↦ 1 + Real.sin (θ τ) • U + (1 - Real.cos (θ τ)) • U ^ 2 from funext fun τ ↦
    rotX_coe (θ τ), htot.deriv, rotX_coe, so3HatMatrix_smul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, ← pow_two, ← pow_succ,
    (by simpa [U, e1_dot_e1] using so3HatMatrix_pow_three ![1, 0, 0] : U ^ 3 = -U)]; module
private lemma mdifferentiable_wahba_so3 (A : Matrix (Fin 3) (Fin 3) ℝ) : MDifferentiable so3I
    𝓘(ℝ, ℝ) (fun g : SO3 ↦ wahbaObj A g.1) := fun R ↦ (differentiableAt_wahbaObj A
  R.1).mdifferentiableAt.comp R (Matrix.mdifferentiable_subtypeVal_specialUnitaryGroup (Fin 3) ℝ R)
private lemma rotX_leftTrivializedGrad_wahba_add (θ c : ℝ) : so3DualEquiv (leftTrivializedGrad
    so3I (fun g : SO3 ↦ wahbaObj wahbaM g.1 + c) (mulInvariantExp (I := so3I) (so3AlgEquiv.symm
    (θ • ![1, 0, 0])))) = 0 := by
  rw [leftTrivializedGrad_def, leftTrivializedDiff_add ((mdifferentiable_wahba_so3 _) _)
    mdifferentiableAt_const, leftTrivializedDiff_const, add_zero,
    so3DualEquiv_leftTrivializedDiff_wahbaObj, rotX_coe]
  ext i; fin_cases i <;> simp [so3VeeMatrix_def, Matrix.mul_apply, pow_two, Fin.sum_univ_three] <;>
    simp [so3HatMatrix_apply]
private lemma so3_rotX_ode {t : ℝ} (ht : 0 < t) :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let Ω : ℝ → Fin 3 → ℝ := fun τ ↦ (τ ^ (-(3 : ℝ))) • ![1, 0, 0]
    J *ᵥ deriv Ω t + ((2 + 1) / t) • (J *ᵥ Ω t) + so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) = 0 := by
  intro J Ω; have hJe1 : J *ᵥ (![1, 0, 0] : Fin 3 → ℝ) = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [J, Matrix.mulVec_diagonal]
  have hdΩ : deriv Ω t = (-(3 : ℝ) * t ^ (-(4 : ℝ))) • ![1, 0, 0] := by
    have hr := Real.hasDerivAt_rpow_const (p := -(3 : ℝ)) (Or.inl ht.ne')
    rw [show -(3 : ℝ) - 1 = -(4 : ℝ) by ring] at hr; exact (hr.smul_const ![1, 0, 0]).deriv
  have hcross : so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) = 0 := by
    dsimp only [Ω]; rw [Matrix.mulVec_smul, hJe1, Matrix.mulVec_smul, so3HatMatrix_smul,
      Matrix.smul_mulVec]; ext i; fin_cases i <;> simp [so3HatMatrix_apply]
  rw [hdΩ, hcross, add_zero]; dsimp only [Ω]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hJe1,
    smul_smul, ← add_smul, (by rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf :
      t ^ (-(4 : ℝ)) = t⁻¹ * t ^ (-(3 : ℝ))), show -(3 : ℝ) * (t⁻¹ * t ^ (-(3 : ℝ))) +
    (2 + 1) / t * t ^ (-(3 : ℝ)) = 0 by field_simp [ht.ne']; ring, zero_smul]
private lemma wahba_diag100_nonconst : wahbaObj wahbaM (so3ExplicitUpdate ![0, 1, 0]).1 ≠
    wahbaObj wahbaM (1 : SO3).1 := by
  rw [wahbaObj_eq_sum_sq, wahbaObj_eq_sum_sq, show (so3ExplicitUpdate ![0, 1, 0]).1 = 1 +
    so3HatMatrix ![0, 1, 0] + (so3HatMatrix ![0, 1, 0]) ^ 2 by rw [coe_so3ExplicitUpdate,
      show ‖WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)‖ = 1 by rw [PiLp.norm_eq_of_L2]; simp
        [Fin.sum_univ_three], Real.arcsin_one, div_one, rodrigues_exp (by simp [dotProduct,
        Fin.sum_univ_three]), Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, one_smul,
      one_smul]]
  simp [Fin.sum_univ_three, so3HatMatrix_apply, pow_two, Matrix.diagonal_apply]
private lemma so3ExplicitUpdate_rotX (c : ℝ) : ∃ θ : ℝ, so3ExplicitUpdate (c • ![1, 0, 0]) =
    mulInvariantExp (I := so3I) (so3AlgEquiv.symm (θ • ![1, 0, 0])) := by
  refine ⟨Real.arcsin ‖WithLp.toLp 2 (c • (![1, 0, 0] : Fin 3 → ℝ))‖ * (c / ‖WithLp.toLp 2 (c •
    (![1, 0, 0] : Fin 3 → ℝ))‖), Subtype.ext ?_⟩; by_cases hc : c = 0
  · subst hc; simp [coe_so3ExplicitUpdate, NormedSpace.exp_zero]
  · have hnr : ‖WithLp.toLp 2 (c • (![1, 0, 0] : Fin 3 → ℝ))‖ ≠ 0 := by
      rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs, hc]
    rw [coe_so3ExplicitUpdate, coe_mulInvariantExp_so3AlgEquiv_symm, so3HatMatrix_smul,
      so3HatMatrix_smul, smul_smul]; congr 1; field_simp [hnr]
private lemma norm_smul_e1_le {c : ℝ} (hc : |c| ≤ 1) : ‖WithLp.toLp 2 (c • (![1, 0, 0] : Fin 3 →
    ℝ))‖ ≤ 1 := by rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs, hc]
private lemma so3ExplicitUpdate_smul_e1_ne_one {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≤ 1) :
    so3ExplicitUpdate (c • ![1, 0, 0]) ≠ 1 := fun h ↦ by
  have hs := so3ExplicitUpdate_eq_skewPart (norm_smul_e1_le hc1)
  rw [show (so3ExplicitUpdate (c • ![1, 0, 0])).1 = 1 from congrArg Subtype.val h,
    Matrix.transpose_one, sub_self, so3VeeMatrix_zero, smul_zero] at hs
  exact hc0 (by simpa using (congrFun hs 0).symm)
private lemma so3_disc_step0_match : (bregmanPhi 2 1 ((1 + 2) / 2) / (2 - 1)) • so3VeeMatrix
    (so3Jd 1 * (discF 0).1 - (discF 0).1ᵀ * so3Jd 1) = (bregmanPhi 2 1 ((2 + 3) / 2) / (3 - 2)) •
      so3VeeMatrix ((discF 1).1 * so3Jd 1 - so3Jd 1 * (discF 1).1ᵀ) := by
  rw [show so3VeeMatrix (so3Jd 1 * (discF 0).1 - (discF 0).1ᵀ * so3Jd 1) = (1 / 2 : ℝ) • ![1, 0, 0]
      by rw [so3Jd_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        ← smul_sub, so3VeeMatrix_smul]; exact so3ExplicitUpdate_eq_skewPart (norm_smul_e1_le
        (by norm_num)), show discF 1 = so3ExplicitUpdate ((27 / 250 : ℝ) • ![1, 0, 0]) from rfl,
    so3ExplicitUpdate_solves_momentum (norm_smul_e1_le (by norm_num)), bregmanPhi_apply,
    bregmanPhi_apply, smul_smul, smul_smul]; congr 1; norm_num
private lemma energy_shift_balance {E0 E1 T0 T1 v0 v1 v2 : ℝ}
    (h0 : E0 = -(bregmanPhiDeriv 2 1 ((1 + 2) / 2) / (2 * (2 - 1))) * T0 + ((2 - 1) / 2) *
      bregmanThetaDeriv 2 1 1 2 * v1 + (bregmanPhi 2 1 ((1 + 2) / 2) / (2 - 1) ^ 2) * T0 +
      (bregmanTheta 2 1 1 1 / 2) * v0 + (bregmanTheta 2 1 1 2 / 2) * v1)
    (h1 : E1 = (bregmanPhiDeriv 2 1 ((2 + 3) / 2) / (2 * (3 - 2))) * T1 - ((3 - 2) / 2) *
      bregmanThetaDeriv 2 1 1 2 * v1 + (bregmanPhi 2 1 ((2 + 3) / 2) / (3 - 2) ^ 2) * T1 +
      (bregmanTheta 2 1 1 2 / 2) * v1 + (bregmanTheta 2 1 1 3 / 2) * v2) :
    let b := (E0 - E1) / 2; -(bregmanPhiDeriv 2 1 ((1 + 2) / 2) / (2 * (2 - 1))) * T0 +
      ((2 - 1) / 2) * bregmanThetaDeriv 2 1 1 2 * (v1 + b) + (bregmanPhi 2 1 ((1 + 2) / 2) /
      (2 - 1) ^ 2) * T0 + (bregmanTheta 2 1 1 1 / 2) * (v0 + b) + (bregmanTheta 2 1 1 2 / 2) *
      (v1 + b) = (bregmanPhiDeriv 2 1 ((2 + 3) / 2) / (2 * (3 - 2))) * T1 - ((3 - 2) / 2) *
      bregmanThetaDeriv 2 1 1 2 * (v1 + b) + (bregmanPhi 2 1 ((2 + 3) / 2) / (3 - 2) ^ 2) * T1 +
      (bregmanTheta 2 1 1 2 / 2) * (v1 + b) + (bregmanTheta 2 1 1 3 / 2) * (v2 + b) := by
  intro b; dsimp only [b]; rw [h0, h1]; simp only [bregmanTheta_apply, bregmanThetaDeriv_apply]
  norm_num; ring
private lemma so3_disc_grad_zero_seq (c : Fin 3 → ℝ) (i : Fin 3) : so3DualEquiv
    (leftTrivializedGrad so3I (fun g ↦ wahbaObj wahbaM g.1 + c i) (discR i)) = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := so3ExplicitUpdate_rotX (1 / 2 : ℝ)
  obtain ⟨θ₁, hθ₁⟩ := so3ExplicitUpdate_rotX (27 / 250 : ℝ); fin_cases i
  · change so3DualEquiv (leftTrivializedGrad so3I _ (discR 0)) = 0
    rw [show discR 0 = mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((0 : ℝ) • ![1, 0, 0])) by
      simp [discR, mulInvariantExp_zero]]; exact rotX_leftTrivializedGrad_wahba_add 0 (c 0)
  · change so3DualEquiv (leftTrivializedGrad so3I _ (discR 1)) = 0
    rw [show discR 1 = mulInvariantExp (I := so3I) (so3AlgEquiv.symm (θ₀ • ![1, 0, 0])) by
      simpa [discR, discF] using hθ₀]; exact rotX_leftTrivializedGrad_wahba_add θ₀ (c 1)
  · have hF0 : discF 0 = so3ExplicitUpdate ((1 / 2 : ℝ) • ![1, 0, 0]) := rfl
    have hF1 : discF 1 = so3ExplicitUpdate ((27 / 250 : ℝ) • ![1, 0, 0]) := rfl
    have hprod : discF 0 * discF 1 =
        mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((θ₀ + θ₁) • ![1, 0, 0])) := by
      have h := congrArg Prod.fst (spltPhi_add θ₁ θ₀ 1 ![1, 0, 0])
      simp only [spltPhi_apply, one_mul, add_comm θ₁ θ₀] at h
      exact (congrArg₂ (· * ·) (hF0.trans hθ₀) (hF1.trans hθ₁)).trans h
    change so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ wahbaObj wahbaM g.1 + c 2)
      (discF 0 * discF 1)) = 0
    rw [hprod]
    exact rotX_leftTrivializedGrad_wahba_add (θ₀ + θ₁) (c 2)
private lemma so3_disc_el_opaque (E0 E1 : ℝ) (hE0 : E0 = discreteEnergyPlus
    (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1 (fun g ↦ wahbaObj wahbaM g.1)) 1 2 1
    (discF 0)) (hE1 : E1 = discreteEnergyMinus (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1)
    2 1 1 (fun g ↦ wahbaObj wahbaM g.1)) 2 3 (discF 0) (discF 1)) : SatisfiesDiscreteEL so3I
    (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1 (fun g ↦ wahbaObj wahbaM g.1 +
    (E0 - E1) / 2)) ![1, 2, 3] discR discF := by
  set t : Fin 3 → ℝ := ![1, 2, 3]; set f := fun M ↦ wahbaObj wahbaM M + (E0 - E1) / 2
  rw [satisfiesDiscreteEL_so3_iff Matrix.transpose_one 2 1 f t discR discF discR_kin t123_pos
    t123_ne (fun i ↦ ((mdifferentiable_wahba_so3 _) (discR i)).add mdifferentiableAt_const)]
  intro k hk; obtain rfl : k = 0 := by ext; omega
  refine ⟨?_, ?_⟩
  · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add, Fin.mk_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, f, so3_disc_grad_zero_seq (fun _ ↦ (E0 - E1) / 2) 1,
      smul_zero, sub_zero, add_zero]; simpa [t] using so3_disc_step0_match
  · have h0 := so3DiscreteEnergyPlus_bregman 1 2 1 (wahbaObj wahbaM) (t123_pos 0) (t123_pos 1)
      (t123_ne 0) (discR 0) (discF 0); have h1 := so3DiscreteEnergyMinus_bregman 1 2 1 (wahbaObj
      wahbaM) (t123_pos 1) (t123_pos 2) (t123_ne 1) (discR 1) (discF 1)
    simp only [discR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hE0 hE1 h0 h1
    rw [← hE0, one_mul] at h0; rw [← hE1] at h1
    simpa [t, discR, f] using energy_shift_balance h0 h1
private lemma prod_disc_el_opaque (E0 E1 : ℝ) (hE0 : E0 = discreteEnergyPlus
    (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1) 2 1 1 (fun q ↦ wahbaObj wahbaM q.1.1 +
    q.2.toAdd 0)) 1 2 (1, Multiplicative.ofAdd 0) (discF 0, Multiplicative.ofAdd (discDx 0)))
    (hE1 : E1 = discreteEnergyMinus (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1) 2 1 1
    (fun q ↦ wahbaObj wahbaM q.1.1 + q.2.toAdd 0)) 2 3 (discF 0, Multiplicative.ofAdd (discDx 0))
    (discF 1, Multiplicative.ofAdd (discDx 1))) :
    let f_disc : SO3 → Euc2 → ℝ := fun M y ↦ wahbaObj wahbaM M.1 + y 0 + (E0 - E1) / 2
    SatisfiesDiscreteEL (so3ProdEucI 2) (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1) 2 1 1
      (fun q ↦ f_disc q.1 q.2.toAdd)) ![1, 2, 3] (fun i ↦ (discR i,
        Multiplicative.ofAdd (discXd i)))
      (fun k ↦ (discF k, Multiplicative.ofAdd (discDx k))) := by
  intro f_disc; set t : Fin 3 → ℝ := ![1, 2, 3]
  have hf_d_mdiff : ∀ i : Fin 3, MDifferentiableAt (so3ProdEucI 2) 𝓘(ℝ, ℝ) (fun q ↦ f_disc q.1
      q.2.toAdd) (discR i, Multiplicative.ofAdd (discXd i)) := fun i ↦ by
    let pt : SO3 × Multiplicative Euc2 := (discR i, Multiplicative.ofAdd (discXd i))
    have hy : MDifferentiableAt (so3ProdEucI 2) 𝓘(ℝ, ℝ) (fun q : SO3 × Multiplicative Euc2 ↦
        q.2.toAdd 0 + (E0 - E1) / 2) pt :=
      (mdiff_comp_toAdd ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
        0).hasFDerivAt.differentiableAt.add_const _)).comp pt mdifferentiableAt_snd
    have hx : MDifferentiableAt (so3ProdEucI 2) 𝓘(ℝ, ℝ) (fun q : SO3 × Multiplicative Euc2 ↦
        wahbaObj wahbaM q.1.1) pt :=
      MDifferentiableAt.comp (g := fun g : SO3 ↦ wahbaObj wahbaM g.1) (f := Prod.fst) pt
        ((mdifferentiable_wahba_so3 wahbaM) (discR i)) mdifferentiableAt_fst
    simpa only [f_disc, add_assoc, Pi.add_def] using hx.add hy
  have hkin_x : ∀ k : Fin 2, discXd k.succ = discXd k.castSucc + discDx k := fun k ↦ by
    fin_cases k
    · simp [discXd, discDx]
    · simp [discXd, discDx]; module
  rw [satisfiesDiscreteEL_so3ProdEuc_iff Matrix.transpose_one 2 1 f_disc t discR discF discXd
    discDx discR_kin hkin_x t123_pos t123_ne hf_d_mdiff]
  intro k hk; obtain rfl : k = 0 := by ext; omega
  refine ⟨?_, ?_, ?_⟩
  · have hgrad : so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f_disc M (discXd 1)) (discR 1)) =
        0 := by simpa [f_disc, add_assoc] using so3_disc_grad_zero_seq (fun _ ↦ discXd 1 0 +
      (E0 - E1) / 2) 1
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add, Fin.mk_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, hgrad, smul_zero, sub_zero, add_zero]
    simpa [t] using so3_disc_step0_match
  · dsimp only [f_disc]; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add,
      Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, bregmanPhi_apply, bregmanTheta_apply, t,
      discDx, Matrix.cons_val_zero, Matrix.cons_val_one, (hasGrad_euc_coord0 _ ((E0 - E1) / 2)
      _).gradient]; norm_num; rw [smul_smul, ← sub_smul, ← add_smul]; congr 1; norm_num
  · let f0 : SO3 → Euc2 → ℝ := fun M y ↦ wahbaObj wahbaM M.1 + y 0; have h0 :=
      so3ProdEuc_discreteEnergyPlus_eq 2 1 2 1 f0 (t123_pos 0) (t123_pos 1) (t123_ne 0) (discR 0)
      (discF 0) (discXd 0) (discDx 0); have h1 := so3ProdEuc_discreteEnergyMinus_eq 2 1 2 1 f0
      (t123_pos 1) (t123_pos 2) (t123_ne 1) (discR 1) (discF 1) (discXd 1) (discDx 1)
    simp only [discR, discXd, discDx, f0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hE0 hE1 h0 h1
    rw [← hE0, one_mul, zero_add] at h0; rw [← hE1, show (127 / 9 : ℝ) • e0Vec + e0Vec =
      (136 / 9 : ℝ) • e0Vec by module] at h1
    simpa [t, discR, discXd, discDx, f_disc] using energy_shift_balance h0 h1
private lemma elgvi_gradF_norm (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A =
    !![0, 1, 0; 0, 0, 0; 0, 0, 0]) (M : SO3) :
    ‖WithLp.toLp 2 (so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ wahbaObj A g.1) M))‖ ≤ 1 := by
  have hrow : M.1 0 0 ^ 2 + M.1 0 1 ^ 2 + M.1 0 2 ^ 2 = 1 := by
    have hMM := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ X 0 0) ((Matrix.mem_orthogonalGroup_iff
      (Fin 3) ℝ).mp M.2.1); simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq, Fin.sum_univ_three] at hMM; linarith [sq (M.1 0 0), sq (M.1 0 1),
      sq (M.1 0 2)]
  rw [← sq_le_one_iff₀ (norm_nonneg _), PiLp.norm_sq_eq_of_L2, show so3DualEquiv
    (leftTrivializedGrad so3I (fun g ↦ wahbaObj A g.1) M) = ![-M.1 0 2, 0, M.1 0 0] by
      rw [leftTrivializedGrad_def, so3DualEquiv_leftTrivializedDiff_wahbaObj]
      ext i; fin_cases i <;> simp [so3VeeMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
        simp [hA], Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (M.1 0 1)]
private lemma bregmanTheta_p2_k1 (τ : ℝ) : bregmanTheta 2 1 1 τ = 2 * τ ^ 3 := by
  rw [bregmanTheta_apply, show (1 + 1 : ℝ) * 2 - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring
private lemma elgvi_update_norm_le {gradF : SO3 → Fin 3 → ℝ} (hgn : ∀ M, ‖WithLp.toLp 2
    (gradF M)‖ ≤ 1) {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 6 / 5) (M : SO3) {μ : Fin 3 → ℝ} (hμ :
    ‖WithLp.toLp 2 μ‖ ≤ 1 / 2) : ‖WithLp.toLp 2 (elgviUpdateVec 2 1 τ (1 / 10) gradF M μ)‖ ≤ 1 := by
  rw [elgviUpdateVec_apply, WithLp.toLp_smul, norm_smul]
  have hc1 : ‖(1 / 10 : ℝ) / bregmanPhi 2 1 (τ + (1 / 10 : ℝ) / 2)‖ ≤ 1 / 5 := by
    have hphi : 1 / 2 ≤ bregmanPhi 2 1 (τ + (1 / 10 : ℝ) / 2) := by
      rw [bregmanPhi_apply, show (1 : ℝ) * 2 + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ τ + (1 / 10 : ℝ) / 2) (n := 3)]
    rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  have hc2 : ‖((1 / 10 : ℝ) / 2) * bregmanTheta 2 1 1 τ‖ ≤ 1 / 5 := by
    rw [bregmanTheta_p2_k1, Real.norm_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ (by linarith) hτ2 3]
  have hdiff : ‖WithLp.toLp 2 (μ - (((1 / 10 : ℝ) / 2) * bregmanTheta 2 1 1 τ) • gradF M)‖ ≤
      7 / 10 := by
    rw [WithLp.toLp_sub, WithLp.toLp_smul]; refine (norm_sub_le _ _).trans (by
      rw [norm_smul]; linarith [hμ, mul_le_mul hc2 (hgn M) (norm_nonneg _) (by norm_num)])
  exact (mul_le_mul hc1 hdiff (norm_nonneg _) (by norm_num)).trans (by norm_num)
private lemma elgvi_step1_norm_le {gradF : SO3 → Fin 3 → ℝ} (hgn : ∀ M, ‖WithLp.toLp 2
    (gradF M)‖ ≤ 1) : ‖WithLp.toLp 2 (elgviStep 2 1 1 (1 / 10) gradF (1, 0)).2‖ ≤ 1 / 2 := by
  let F0 := so3ExplicitUpdate (elgviUpdateVec 2 1 1 (1 / 10) gradF 1 0)
  have horth : ∀ v : Fin 3 → ℝ, ‖WithLp.toLp 2 (F0.1ᵀ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hdot : (F0.1ᵀ *ᵥ v) ⬝ᵥ (F0.1ᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp F0.2.1,
        Matrix.one_mulVec]
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
  have h1 : ‖WithLp.toLp 2 (F0.1ᵀ *ᵥ (0 - ((1 / 10 : ℝ) / 2 * bregmanTheta 2 1 1 1) • gradF 1))‖ ≤
      1 / 10 := by
    rw [horth, zero_sub, WithLp.toLp_neg, norm_neg, WithLp.toLp_smul, norm_smul, show
      ‖(1 / 10 : ℝ) / 2 * bregmanTheta 2 1 1 1‖ = 1 / 10 by simp [bregmanTheta_apply]]
    simpa using mul_le_mul_of_nonneg_left (hgn 1) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h2 : ‖WithLp.toLp 2 (((1 / 10 : ℝ) / 2 * bregmanTheta 2 1 1 (1 + 1 / 10)) • gradF (1 * F0))‖
      ≤ 3 / 20 := by
    rw [WithLp.toLp_smul, norm_smul, bregmanTheta_p2_k1, Real.norm_of_nonneg (by positivity)]
    have hc : (1 / 10 : ℝ) / 2 * (2 * (1 + 1 / 10) ^ 3) ≤ 3 / 20 := by norm_num
    exact (mul_le_mul hc (hgn _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [elgviStep_apply, WithLp.toLp_sub]; linarith [norm_sub_le (WithLp.toLp 2 (F0.1ᵀ *ᵥ
    (0 - ((1 / 10 : ℝ) / 2 * bregmanTheta 2 1 1 1) • gradF 1))) (WithLp.toLp 2 (((1 / 10 : ℝ) / 2 *
    bregmanTheta 2 1 1 (1 + 1 / 10)) • gradF (1 * F0)))]

/-! ### 1. Extended Discrete Mechanics Witness (Proposition 1 & Energy Conservation) -/
/-- Joint non-vacuity witness for `ExtendedDiscrete.lean`. -/
theorem extendedDiscrete_prop1_witness :
    let t : Fin 3 → ℝ := ![1, 2, 3]; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : Fin 3 → Multiplicative (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ Multiplicative.ofAdd ((i.1 : ℝ) • e₀)
    let f : Fin 2 → Multiplicative (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Multiplicative.ofAdd e₀
    let L_d : ℝ → ℝ → Multiplicative (EuclideanSpace ℝ (Fin 2)) →
        Multiplicative (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun t₀ t₁ _ f₀ ↦ ((1 / 2 : ℝ) * ‖f₀.toAdd‖ ^ 2) / (t₁ - t₀)
    (t 0 < t 1 ∧ t 1 < t 2) ∧ (g 0 ≠ g 1 ∧ g 1 ≠ g 2) ∧ IsDiscreteKinematics g f ∧
      (∀ s t₀ t₁ g₀ f₀, L_d (t₀ + s) (t₁ + s) g₀ f₀ = L_d t₀ t₁ g₀ f₀) ∧
      SatisfiesDiscreteEL (eucI 2) L_d t g f ∧
      extLegendreTransformPlus (eucI 2) L_d (t 0) (t 1) (g 0) (f 0) =
        extLegendreTransformMinus (eucI 2) L_d (t 1) (t 2) (g 1) (f 1) ∧
      (discreteEnergyPlus L_d (t 0) (t 1) (g 0) (f 0) = 1 / 2 ∧
        discreteEnergyPlus L_d (t 1) (t 2) (g 1) (f 1) = 1 / 2) := by
  intro t e₀ g f L_d
  have hkin : IsDiscreteKinematics g f := (isDiscreteKinematics_iff g f).mpr fun k ↦ by
    fin_cases k
    · simp only [g, f, ← ofAdd_add]; congr 1; simp
    · simp only [g, f, ← ofAdd_add]; congr 1; norm_num; module
  have hd : ∀ i : Fin 2, t i.succ - t i.castSucc = 1 := fun i ↦ by fin_cases i <;> simp [t] <;>
    norm_num
  have hEp : ∀ i : Fin 2, discreteEnergyPlus L_d (t i.castSucc) (t i.succ) (g i.castSucc) (f i) =
      1 / 2 := fun i ↦ by
    rw [discreteEnergyPlus_def, (((((hasDerivAt_id' _).sub_const _).inv (by rw [hd]; exact
      one_ne_zero)).const_mul _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [L_d]; rw [div_eq_mul_inv]; rfl)).deriv]
    simp only [f, e₀, hd i, toAdd_ofAdd, e0Vec_norm]; norm_num
  have hEm1 : discreteEnergyMinus L_d (t 1) (t 2) (g 1) (f 1) = 1 / 2 := by
    rw [discreteEnergyMinus_def, (((((hasDerivAt_const (t 1) (t 2)).sub (hasDerivAt_id'
      (t 1))).inv (by simp [t]; norm_num)).const_mul ((1 / 2 : ℝ) * ‖(f 1).toAdd‖ ^ 2))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [L_d]; rw [div_eq_mul_inv]; rfl)).deriv]
    simp only [t, f, e₀, toAdd_ofAdd, e0Vec_norm]; norm_num
  have heq : ∀ i : Fin 2, (fun y ↦ L_d (t i.castSucc) (t i.succ) (g i.castSucc) y) =
      eucDiscreteKinEnergy := fun i ↦ funext fun y ↦ by
    dsimp only [L_d]; rw [eucDiscreteKinEnergy_apply, hd i, div_one]
  have hEp0 := hEp 0; have hEp1 := hEp 1; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two] at hEp0 hEp1
  have hF_eq : extLegendreTransformPlus (eucI 2) L_d (t 0) (t 1) (g 0) (f 0) =
      extLegendreTransformMinus (eucI 2) L_d (t 1) (t 2) (g 1) (f 1) := by
    have hkin0 := (isDiscreteKinematics_iff g f).mp hkin 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hkin0
    rw [extLegendreTransformPlus_def, extLegendreTransformMinus_def, hEp0, hEm1, ← hkin0,
      discreteMomentumPlus_def, discreteMomentumMinus_def, dualAd_euc, show (fun x ↦ L_d (t 1)
        (t 2) x (f 1)) = fun _ ↦ ((1 / 2 : ℝ) * ‖(f 1).toAdd‖ ^ 2) / (t 2 - t 1) from rfl,
      leftTrivializedDiff_const, neg_zero, zero_add]
    have h0 := heq 0; have h1 := heq 1; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two] at h0 h1; rw [h0, h1]
  refine ⟨by simp [t]; norm_num, ⟨fun h ↦ e0Vec_ne (by simpa [g, e₀] using (congrArg
    Multiplicative.toAdd h).symm), fun h ↦ e0Vec_ne (by simpa [g, e₀, two_smul] using (congrArg
      Multiplicative.toAdd h).symm)⟩, hkin, fun _ _ _ _ _ ↦ by dsimp only [L_d]; ring_nf, ?_,
    hF_eq, hEp0, hEp1⟩
  rw [satisfiesDiscreteEL_iff_extLegendreTransform_eq L_d t g f hkin]; intro k hk
  obtain rfl : k = 0 := by ext; omega
  simpa using hF_eq

/-! ### 2. Continuous Euclidean Bregman Witness (Proposition 2 & Section IV.A) -/
/-- Joint non-vacuity witness for `BregmanContinuous.lean` and `euc_bregmanEL_convergence_rate`. -/
theorem bregmanContinuous_euclidean_prop2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t⁻¹ • e₀
    IsInertiaOperator (eucInertiaOp 2) ∧ f e₀ ≠ f 0 ∧ x 1 ≠ x 2 ∧ ConvexOn ℝ Set.univ f ∧
      (∀ y, DifferentiableAt ℝ f y) ∧ (∀ y, f 0 ≤ f y) ∧ ContDiffOn ℝ 2 x (Set.Ioi 0) ∧
      SatisfiesContinuousEL (eucI 2) (bregmanLagrangian (eucI 2) (eucInertiaOp 2) 2 (1 / 4) 1
        (fun g ↦ f g.toAdd)) (fun t ↦ Multiplicative.ofAdd (x t))
        (leftTrivializedVelocity (eucI 2) (fun t ↦ Multiplicative.ofAdd (x t))) (Set.Ioi 0) ∧
      SatisfiesBregmanEL (eucI 2) (eucInertiaOp 2) 2 (1 / 4) 1 (fun g ↦ f g.toAdd)
        (fun t ↦ Multiplicative.ofAdd (x t))
        (leftTrivializedVelocity (eucI 2) (fun t ↦ Multiplicative.ofAdd (x t))) (Set.Ici 1) ∧
      (fun t : ℝ ↦ f (x t) - f 0) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-(2 : ℝ))) := by
  intro e₀ f x; have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hasGradientAt_quartic_euc
    y).differentiableAt; have hmin : ∀ y, f 0 ≤ f y := fun y ↦ by simp [f]
  have hx_cd : ContDiffOn ℝ 2 x (Set.Ioi 0) := (contDiffOn_id.inv fun _ ht ↦ ne_of_gt ht).smul
    contDiffOn_const
  have hode : ∀ t ∈ Set.Ioi (0 : ℝ), deriv (deriv x) t + ((2 + 1) / t) • deriv x t +
      ((1 / 4 : ℝ) * 2 ^ 2 * t ^ ((2 : ℝ) - 2)) • gradient f (x t) = 0 := fun _ ht ↦
    euc_quartic_ode ht
  have hBEL := (satisfiesBregmanEL_euclidean_iff 2 (1 / 4) f x
    (Set.Ici 1)).mpr fun t ht ↦ hode t (lt_of_lt_of_le one_pos ht)
  have hx_ne : x 1 ≠ x 2 := fun h ↦ by
    have hn := congrArg norm h
    simp [x, e₀, norm_smul, PiLp.norm_single] at hn
  exact ⟨isInertiaOperator_eucInertiaOp 2, by simp [f, e₀], hx_ne, convexOn_quartic_euc, hf_diff,
    hmin, hx_cd, (satisfiesContinuousEL_bregmanLagrangian_euclidean_iff two_ne_zero isOpen_Ioi
      Subset.rfl hx_cd (fun t _ ↦ hf_diff (x t))).mpr hode, hBEL,
    euc_bregmanEL_convergence_rate (n := 2) (p := 2) (C := 1 / 4) (t₀ := 1) (D := Set.univ)
      (by norm_num) (by norm_num) one_pos trivial (fun _ _ ↦ trivial) convexOn_quartic_euc
      (fun y _ ↦ hf_diff y) (fun y _ ↦ hmin y)
      (fun s hs ↦ hx_cd.contDiffAt (Ioi_mem_nhds (lt_of_lt_of_le one_pos hs))) hBEL⟩

/-! ### 3. Continuous `SO(3)` Bregman Witness (Section II.A, Prop. 2 Part 1, Section IV.B) -/
/-- Joint non-vacuity witness for `ExtendedContinuous.lean`, `BregmanContinuous.lean`, and
`SO3Integrator.lean`. -/
theorem bregmanContinuous_so3_witness :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := wahbaObj (Matrix.diagonal ![1, 0, 0])
    let R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ↦
      mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((-(1 / 2 : ℝ) * t ^ (-(2 : ℝ))) • ![1, 0, 0]))
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ (t ^ (-(3 : ℝ))) • ![1, 0, 0]
    J.PosDef ∧ IsInertiaOperator (so3InertiaOp J) ∧ R 1 ≠ R 2 ∧
      f (so3ExplicitUpdate ![0, 1, 0]).1 ≠ f (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 ∧
      IsKinematicsCurve so3I R (fun t ↦ so3AlgEquiv.symm (Ω t)) (Set.Ioi 0) ∧
      SatisfiesBregmanEL so3I (so3InertiaOp J) 2 1 1 (fun g ↦ f g.1) R
        (fun t ↦ so3AlgEquiv.symm (Ω t)) (Set.Ioi 0) ∧
      SatisfiesContinuousEL so3I (bregmanLagrangian so3I (so3InertiaOp J) 2 1 1 (fun g ↦ f g.1))
        R (fun t ↦ so3AlgEquiv.symm (Ω t)) (Set.Ioi 0) := by
  intro J f R Ω
  have hJ_pd : J.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR_ne : R 1 ≠ R 2 := fun h ↦ by
    have h21 := congrArg (fun M : SO3 ↦ M.1 2 1) h; dsimp only [R] at h21; rw [rotX_coe, rotX_coe]
      at h21; have hsin : ∀ θ : ℝ, ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin θ •
      so3HatMatrix ![1, 0, 0] + (1 - Real.cos θ) • so3HatMatrix ![1, 0, 0] ^ 2) 2 1 = Real.sin θ :=
      fun θ ↦ by simp [so3HatMatrix_apply, pow_two]
    rw [hsin, hsin] at h21; exact (Real.strictMonoOn_sin ⟨by linarith [Real.two_le_pi], by
      norm_num; linarith [Real.two_le_pi]⟩ ⟨by norm_num; linarith [Real.two_le_pi], by
      linarith [Real.two_le_pi]⟩ (by norm_num)).ne h21
  have hkin := (isKinematicsCurve_so3_iff R Ω (Set.Ioi 0) rotX_curve_mdiff).mpr fun _ ht ↦
    rotX_curve_deriv ht; have hΩ_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Ω t := fun t ht ↦
    (Real.differentiableAt_rpow_const_of_ne (-(3 : ℝ)) ht.ne').smul_const ![1, 0, 0]
  have hode : ∀ t ∈ Set.Ioi (0 : ℝ), J *ᵥ deriv Ω t + ((2 + 1) / t) • (J *ᵥ Ω t) + so3HatMatrix
      (Ω t) *ᵥ (J *ᵥ Ω t) + ((1 : ℝ) * 2 ^ 2 * t ^ ((2 : ℝ) - 2)) • so3DualEquiv
      (leftTrivializedGrad so3I (fun g ↦ f g.1) (R t)) = 0 := fun t ht ↦ by
    rw [show so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R t)) = 0 by
      simpa [f, R] using rotX_leftTrivializedGrad_wahba_add (-(1 / 2 : ℝ) * t ^ (-(2 : ℝ))) 0,
      smul_zero, add_zero]; exact so3_rotX_ode ht
  exact ⟨hJ_pd, isInertiaOperator_so3InertiaOp hJ_pd, hR_ne, wahba_diag100_nonconst, hkin,
    (satisfiesBregmanEL_so3_iff J 2 1 f R Ω (Set.Ioi 0) hΩ_diff).mpr ⟨hkin, hode⟩,
    (satisfiesContinuousEL_so3_iff (Matrix.diagonal_transpose _) two_ne_zero isOpen_Ioi Subset.rfl
      rotX_curve_mdiff hΩ_diff (fun t _ ↦ mdifferentiable_wahba_so3 _ (R t))).mpr ⟨fun _ ht ↦
      rotX_curve_deriv ht, hode⟩⟩

/-! ### 4. Discrete Euclidean Bregman Witness (Propositions 3 & 4, Time-Reversal) -/
/-- Joint non-vacuity witness for `BregmanDiscrete.lean` and `EuclideanIntegrator.lean`. -/
theorem bregmanDiscrete_euclidean_prop3_prop4_witness :
    let t : Fin 3 → ℝ := ![1, 2, 3]; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Δx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(127 / 9 : ℝ) • e₀, e₀]
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, (127 / 9 : ℝ) • e₀, (136 / 9 : ℝ) • e₀]
    let b : ℝ := -(907 / 24 : ℝ); let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 + b
    let L_d := bregmanDiscreteLagrangian (eucDiscreteKinEnergy (n := 2)) 2 1 1 (fun g ↦ f g.toAdd)
    let g : Fin 3 → Multiplicative (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Multiplicative.ofAdd (x i)
    let fG : Fin 2 → Multiplicative (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ Multiplicative.ofAdd (Δx k)
    (t 0 < t 1 ∧ t 1 < t 2) ∧ (Δx 0 ≠ 0 ∧ Δx 1 ≠ 0) ∧ f (x 0) ≠ f (x 1) ∧
      IsDiscreteKinematics g fG ∧ IsSelfAdjointDiscreteLagrangian L_d ∧
      SatisfiesDiscreteEL (eucI 2) L_d t g fG ∧
      SatisfiesDiscreteEL (eucI 2) L_d (fun i ↦ t i.rev) (fun i ↦ g i.rev)
        (fun k ↦ (fG k.rev)⁻¹) := by
  intro t e₀ Δx x b f L_d g fG
  have hkin_x : ∀ k : Fin 2, x k.succ = x k.castSucc + Δx k := fun k ↦ by
    fin_cases k
    · simp [x, Δx]
    · simp [x, Δx]; module
  have hkin : IsDiscreteKinematics g fG := (isDiscreteKinematics_iff g fG).mpr fun k ↦ by
    dsimp only [g, fG]; rw [← ofAdd_add, hkin_x k]
  have hsa := isSelfAdjointDiscreteLagrangian_euc (n := 2) 2 1 1 (fun g ↦ f g.toAdd); have hf_grad :
    ∀ y : Euc2, HasGradientAt f e₀ y := fun y ↦ by simpa [f] using hasGrad_euc_coord0 0 b y
  have hDEL : SatisfiesDiscreteEL (eucI 2) L_d t g fG := by
    rw [satisfiesDiscreteEL_bregman_euclidean_iff 2 1 f t x Δx hkin_x t123_pos t123_ne (fun i ↦
      (hf_grad (x i)).differentiableAt)]; intro k hk; obtain rfl : k = 0 := by ext; omega
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, (hf_grad _).gradient, bregmanPhi_apply,
      bregmanPhiDeriv_apply, bregmanTheta_apply, bregmanThetaDeriv_apply, t, x, Δx, f, b]
    refine ⟨?_, by simp [e₀]; norm_num⟩; simp only [Fin.val_zero, zero_add, Fin.mk_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [smul_smul, ← sub_smul, ← add_smul]; congr 1; norm_num
  have hL_diff : ∀ k : Fin 2, MDifferentiableAt ((eucI 2).prod (eucI 2)) 𝓘(ℝ, ℝ) (fun q :
      Multiplicative Euc2 × Multiplicative Euc2 ↦ L_d (t k.castSucc) (t k.succ) q.1 q.2)
      (g k.castSucc, fG k) := fun k ↦ by
    rw [show (fun q : Multiplicative Euc2 × Multiplicative Euc2 ↦ L_d (t k.castSucc) (t k.succ) q.1
      q.2) = fun q ↦ ((bregmanPhi 2 1 (t k.castSucc + (t k.succ - t k.castSucc) / 2) / (t k.succ -
      t k.castSucc)) * eucDiscreteKinEnergy q.2 - ((t k.succ - t k.castSucc) / 2 * bregmanTheta 2
      1 1 (t k.castSucc)) * f q.1.toAdd) - ((t k.succ - t k.castSucc) / 2 * bregmanTheta 2 1 1
      (t k.succ)) * f (q.1 * q.2).toAdd from funext fun q ↦ by simp only [L_d,
      bregmanDiscreteLagrangian_apply, mul_assoc]]
    exact ((((mdifferentiableAt_eucDiscreteKinEnergy (fG k)).comp (g k.castSucc, fG k)
      mdifferentiableAt_snd).const_smul _).sub (((mdiff_comp_toAdd
      (hf_grad _).differentiableAt).comp (g k.castSucc, fG k) mdifferentiableAt_fst).const_smul
      _)).sub (((mdiff_comp_toAdd (hf_grad _).differentiableAt).comp (g k.castSucc, fG k)
      ((contMDiff_mul (eucI 2) 1).mdifferentiableAt one_ne_zero)).const_smul _)
  exact ⟨by simp [t]; norm_num, ⟨by simp [Δx, e₀], by simp [Δx, e₀]⟩, by simp [f, x, e₀, b],
    hkin, hsa, hDEL, (satisfiesDiscreteEL_reverse L_d hsa t g fG hkin hL_diff).mpr hDEL⟩

/-! ### 5. Discrete `SO(3)` Bregman Witness (Proposition 5 & Explicit `arcsin` Update) -/
/-- Joint non-vacuity witness for `SO3Integrator.lean` with `N = 2` and shifted Wahba objective. -/
theorem bregmanDiscrete_so3_prop5_witness :
    let t : Fin 3 → ℝ := ![1, 2, 3]
    let F : Fin 2 → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ![so3ExplicitUpdate ((1 / 2 : ℝ) • ![1, 0, 0]), so3ExplicitUpdate ((27 / 250 : ℝ) •
        ![1, 0, 0])]
    let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := ![1, F 0, F 0 * F 1]
    let f0 : Matrix (Fin 3) (Fin 3) ℝ → ℝ := wahbaObj (Matrix.diagonal ![1, 0, 0])
    let E0 := discreteEnergyPlus (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1
      (fun g ↦ f0 g.1)) (t 0) (t 1) (R 0) (F 0)
    let E1 := discreteEnergyMinus (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1
      (fun g ↦ f0 g.1)) (t 1) (t 2) (R 1) (F 1)
    let b : ℝ := (E0 - E1) / 2; let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun M ↦ f0 M + b
    let L_d := bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1 (fun g ↦ f g.1)
    (t 0 < t 1 ∧ t 1 < t 2) ∧ (F 0 ≠ 1 ∧ F 1 ≠ 1) ∧ (∀ k : Fin 2, 1 ≤ (F k).1.trace) ∧
      f (so3ExplicitUpdate ![0, 1, 0]).1 ≠ f (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 ∧
      IsDiscreteKinematics R F ∧ IsSelfAdjointDiscreteLagrangian L_d ∧
      SatisfiesDiscreteEL so3I L_d t R F ∧
      F 0 = so3ExplicitUpdate (((t 1 - t 0) / bregmanPhi 2 1 ((t 0 + t 1) / 2)) •
        (((27 / 32 : ℝ) • ![1, 0, 0]) - (((t 1 - t 0) / 2) * bregmanTheta 2 1 1 (t 0)) •
          so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R 0)))) := by
  intro t F R f0 E0 E1 b f L_d; exact ⟨by simp [t]; norm_num, ⟨so3ExplicitUpdate_smul_e1_ne_one
    (by norm_num) (by norm_num), so3ExplicitUpdate_smul_e1_ne_one (by norm_num) (by norm_num)⟩,
    fun k ↦ by fin_cases k <;> exact one_le_trace_so3ExplicitUpdate (norm_smul_e1_le (by norm_num)),
    fun h ↦ wahba_diag100_nonconst (by dsimp only [f, f0] at h; linarith), discR_kin,
    isSelfAdjointDiscreteLagrangian_so3 Matrix.transpose_one 2 1 1 f, so3_disc_el_opaque E0 E1 rfl
    rfl, by have hg0 := so3_disc_grad_zero_seq (fun _ ↦ b) 0; simp only [f, f0] at *; rw [hg0,
      smul_zero, sub_zero, smul_smul, show ((t 1 - t 0) / bregmanPhi 2 1 ((t 0 + t 1) / 2) *
      (27 / 32 : ℝ)) = 1 / 2 by simp only [bregmanPhi_apply, t]; norm_num]; rfl⟩

/-! ### 6. Product Integrator Witnesses on `SO(3) × ℝ²` (Section IV.C) -/
/-- Continuous and discrete joint non-vacuity witness for `ProductIntegrator.lean`. -/
theorem productIntegrator_witness :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f_cont : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun R x ↦ wahbaObj (Matrix.diagonal ![1, 0, 0]) R.1 + (1 / 4 : ℝ) * ‖x‖ ^ 4
    let R_c : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ↦
      mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((-(1 / 2 : ℝ) * t ^ (-(2 : ℝ))) • ![1, 0, 0]))
    let Ω_c : ℝ → Fin 3 → ℝ := fun t ↦ (t ^ (-(3 : ℝ))) • ![1, 0, 0]
    let x_c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t⁻¹ • e₀; let t : Fin 3 → ℝ := ![1, 2, 3]
    let F : Fin 2 → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ![so3ExplicitUpdate ((1 / 2 : ℝ) • ![1, 0, 0]), so3ExplicitUpdate ((27 / 250 : ℝ) •
        ![1, 0, 0])]
    let R_d : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := ![1, F 0, F 0 * F 1]
    let Δx : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(127 / 9 : ℝ) • e₀, e₀]
    let x_d : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, (127 / 9 : ℝ) • e₀, (136 / 9 : ℝ) • e₀]
    let f0 : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun M y ↦ wahbaObj (Matrix.diagonal ![1, 0, 0]) M.1 + y 0
    let E0 := discreteEnergyPlus (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1) 2 1 1
      (fun q ↦ f0 q.1 q.2.toAdd)) (t 0) (t 1) (R_d 0, Multiplicative.ofAdd (x_d 0))
      (F 0, Multiplicative.ofAdd (Δx 0))
    let E1 := discreteEnergyMinus (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1) 2 1 1
      (fun q ↦ f0 q.1 q.2.toAdd)) (t 1) (t 2) (R_d 1, Multiplicative.ofAdd (x_d 1))
      (F 1, Multiplicative.ofAdd (Δx 1))
    let b : ℝ := (E0 - E1) / 2
    let f_disc : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun M y ↦ f0 M y + b
    IsInertiaOperator (so3ProdEucInertiaOp 2 J) ∧
      SatisfiesContinuousEL (so3ProdEucI 2) (bregmanLagrangian (so3ProdEucI 2)
        (so3ProdEucInertiaOp 2 J) 2 (1 / 4) 1 (fun q ↦ f_cont q.1 q.2.toAdd))
        (fun t ↦ (R_c t, Multiplicative.ofAdd (x_c t)))
        (fun t ↦ (so3ProdEucAlgEquiv 2).symm (Ω_c t, deriv x_c t)) (Set.Ioi 0) ∧
      IsSelfAdjointDiscreteLagrangian (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1)
        2 1 1 (fun q ↦ f_disc q.1 q.2.toAdd)) ∧
      SatisfiesDiscreteEL (so3ProdEucI 2) (bregmanDiscreteLagrangian (so3ProdEucKinEnergy 2 1)
        2 1 1 (fun q ↦ f_disc q.1 q.2.toAdd)) t (fun i ↦ (R_d i, Multiplicative.ofAdd (x_d i)))
        (fun k ↦ (F k, Multiplicative.ofAdd (Δx k))) := by
  intro J e₀ f_cont R_c Ω_c x_c t F R_d Δx x_d f0 E0 E1 b f_disc
  have hf_c_mdiff : ∀ t ∈ Set.Ioi (0 : ℝ), MDifferentiableAt (so3ProdEucI 2) 𝓘(ℝ, ℝ) (fun q ↦
      f_cont q.1 q.2.toAdd) (R_c t, Multiplicative.ofAdd (x_c t)) := fun t _ ↦
    (((mdifferentiable_wahba_so3 wahbaM) (R_c t)).comp (R_c t, Multiplicative.ofAdd (x_c t))
      mdifferentiableAt_fst).add ((mdiff_comp_toAdd (hasGradientAt_quartic_euc
      (x_c t)).differentiableAt).comp (R_c t, Multiplicative.ofAdd (x_c t)) mdifferentiableAt_snd)
  exact ⟨isInertiaOperator_so3ProdEucInertiaOp 2 (Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> norm_num), (by
    rw [satisfiesContinuousEL_so3ProdEuc_iff (Matrix.diagonal_transpose _) two_ne_zero isOpen_Ioi
      Subset.rfl rotX_curve_mdiff (fun t ht ↦ (Real.differentiableAt_rpow_const_of_ne (-(3 : ℝ))
      ht.ne').smul_const ![1, 0, 0]) (fun _ ht ↦ (hasDerivAt_inv_smul_e0 ht).differentiableAt)
      (fun _ ht ↦ (hasDerivAt_deriv_inv_smul_e0 ht).differentiableAt) hf_c_mdiff]
    refine ⟨⟨fun _ ht ↦ rotX_curve_deriv ht, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · rw [show so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f_cont M (x_c t)) (R_c t)) = 0 by
        simpa [f_cont, R_c] using rotX_leftTrivializedGrad_wahba_add (-(1 / 2 : ℝ) * t ^
          (-(2 : ℝ))) ((1 / 4 : ℝ) * ‖x_c t‖ ^ 4), smul_zero, add_zero]; exact so3_rotX_ode ht
    · rw [(hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_quartic_euc
        (x_c t)).hasFDerivAt.const_add _)).gradient.trans (hasGradientAt_quartic_euc
        (x_c t)).gradient.symm]; exact euc_quartic_ode ht),
    isSelfAdjointDiscreteLagrangian_so3ProdEuc (n := 2) Matrix.transpose_one 2 1 1 f_disc,
    prod_disc_el_opaque E0 E1 rfl rfl⟩

/-! ### 7. Wahba, Camera Reprojection, and `ELGVI` Trajectory Witness (Section V) -/
/-- Joint non-vacuity witness for `WahbaReprojection.lean` and `VariationalSchemes.lean`. -/
theorem wahba_reprojection_elgvi_witness :
    let A_w : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, -2, 1]
    let p_cam : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 1], ![0, 1, 1] ]
    let P_cam : Fin 2 → Fin 4 → ℝ := ![ ![0, 0, 1, 1], ![0, 1, 1, 1] ]
    let A_e : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let f_e : Matrix (Fin 3) (Fin 3) ℝ → ℝ := wahbaObj A_e
    let gradF := fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f_e g.1) R)
    let state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) := (1, 0)
    let traj := elgviTraj 2 1 1 (1 / 10) gradF state₀
    let t : Fin 3 → ℝ := fun i ↦ 1 + (i.1 : ℝ) * (1 / 10 : ℝ)
    let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun i ↦ (traj i.1).1
    let F : Fin 2 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun k ↦ so3ExplicitUpdate
      (elgviUpdateVec 2 1 (t k.castSucc) (1 / 10) gradF (R k.castSucc) (traj k.1).2)
    let L_d := bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) 2 1 1 (fun g ↦ f_e g.1)
    A_w.det < 0 ∧ wahbaObj A_w (wahbaOpt A_w).1 < wahbaObj A_w 1 ∧
      (wahbaOpt A_w).1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ (∀ i : Fin 2, 0 < p_cam i 2 ∧
        0 < cameraProject 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (P_cam i) 2) ∧
      reprojectionError 1 p_cam P_cam 1 0 ≠ 0 ∧ reprojectionGradSnd 1 p_cam P_cam 1 0 ≠ 0 ∧
      (∀ k : Fin 2, ‖WithLp.toLp 2 (elgviUpdateVec 2 1 (t k.castSucc) (1 / 10) gradF
        (traj k.1).1 (traj k.1).2)‖ ≤ 1) ∧
      (∀ k : Fin 2, so3DualEquiv (discreteMomentumMinus so3I L_d (t k.castSucc) (t k.succ)
        (R k.castSucc) (F k)) = (traj k.1).2 ∧ so3DualEquiv (discreteMomentumPlus so3I L_d
        (t k.castSucc) (t k.succ) (R k.castSucc) (F k)) = (traj k.succ.1).2 ∧ 1 ≤ (F k).1.trace) ∧
      discreteMomentumPlus so3I L_d (t 0) (t 1) (R 0) (F 0) =
        discreteMomentumMinus so3I L_d (t 1) (t 2) (R 1) (F 1) ∧
      (∀ k : ℕ, (traj k).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        (traj k).1.1ᵀ * (traj k).1.1 = 1 ∧ (traj k).1.1.det = 1) := by
  intro A_w p_cam P_cam A_e f_e gradF state₀ traj t R F L_d
  have hQ_mem : Matrix.diagonal ![1, -1, -1] ∈ SO3 := Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]), by rw [Matrix.det_diagonal]; simp
      [Fin.prod_univ_three]⟩
  have hgn := elgvi_gradF_norm A_e rfl; have htraj0 : traj 0 = (1, 0) := elgviTraj_zero _ _ _ _ _ _
  have ha_all : ∀ k : Fin 2, ‖WithLp.toLp 2 (elgviUpdateVec 2 1 (t k.castSucc) (1 / 10) gradF
      (traj k.1).1 (traj k.1).2)‖ ≤ 1 := fun k ↦ by
    fin_cases k <;> dsimp
    · rw [show t 0 = 1 by simp [t], htraj0]
      exact elgvi_update_norm_le hgn le_rfl (by norm_num) 1 (by simp)
    · rw [show t 1 = 1 + 1 / 10 by simp [t], show traj 1 = elgviStep 2 1 1 (1 / 10) gradF (1, 0)
        by simp [traj, elgviTraj_succ, elgviTraj_zero, state₀]]
      exact elgvi_update_norm_le hgn (by norm_num) (by norm_num) _ (elgvi_step1_norm_le hgn)
  have htraj := elgviTraj_satisfies_discreteMomentum 2 1 1 (1 / 10) f_e state₀ 2 (by norm_num)
    (fun k ↦ by rw [bregmanPhi_apply]; fin_cases k <;> dsimp [t] <;> positivity) (fun i ↦
    (mdifferentiable_wahba_so3 A_e) (traj i.1).1) ha_all
  exact ⟨by rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three], lt_of_le_of_lt
    (wahbaObj_wahbaOpt_le A_w ⟨Matrix.diagonal ![1, -1, -1], hQ_mem⟩) (by simp only
      [wahbaObj_eq_sum_sq, A_w, Matrix.diagonal_apply, Matrix.one_apply]; norm_num
      [Fin.sum_univ_three]), (wahbaOpt A_w).2, fun i ↦ by fin_cases i <;> simp [p_cam,
      cameraProject_eq, P_cam, Fin.init], by rw [reprojectionError_eq_sum_coords]; simp [p_cam,
      cameraProject_eq, P_cam, Fin.sum_univ_two, Fin.init], fun h ↦ by
      have h0 := congrFun h 0
      simp [reprojectionGradSnd_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      simp [dehomogJacobian_def, cameraProject_eq, p_cam, P_cam, Fin.init] at h0,
    ha_all, htraj.1, htraj.2 0 (by decide), elgviTraj_mem_specialOrthogonalGroup 2 1 1 (1 / 10)
    gradF state₀⟩

end Papers.arxiv_2103_14166
