module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xingdong Feng, Yuan Gao, Jian Huang, Yuling Jiao, Xu Liu,
"Relative Entropy Gradient Sampler for Unnormalized Distributions",
arXiv:2110.02787 (v1), https://arxiv.org/abs/2110.02787.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_02787.RelativeEntropyFlow
public import Papers.arxiv_2110_02787.GaussianMixtures
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3 Gradient Flow, First Variation, Continuity Equation, and Energy Dissipation Non-Vacuity

This module provides unconditional, non-degenerate joint-hypothesis non-vacuity witnesses on
concrete Gaussian and Gaussian-mixture densities over $(\mathbb{R}, \mathrm{volume})$ and
$(\mathbb{R}^1, \mathrm{volume})$ for the Section 3 gradient flow, Gâteaux first-variation,
continuity equation (Equation 4), and energy dissipation (Equation 6) theorems in
`Papers/arxiv_2110_02787/RelativeEntropyFlow.lean`.

## Main declarations

* `Papers.arxiv_2110_02787.isParticleFlowTrajectory_gaussianDensity1D_nondegenerate`:
  Non-degenerate 1D Gaussian particle flow trajectory $X_t = x_0 e^{-t/2}$ for
  $p = \mathcal{N}(0, 1)$, $q = \mathcal{N}(0, 2)$, with velocity $-1/2$ at $x = 1$.
* `Papers.arxiv_2110_02787.hasDerivAt_relativeEntropyFunctional_perturbation_gaussianMixture`:
  Joint instantiation of `hasDerivAt_relativeEntropyFunctional_perturbation` on the bimodal
  mixture $q = \frac{1}{2}\mathcal{N}(1,1) + \frac{1}{2}\mathcal{N}(-1,1)$ with $h = p - q$.
* `Papers.arxiv_2110_02787.continuityEq_energyDissipation_gaussian1D`:
  Joint instantiation on `EuclideanSpace ℝ (Fin 1)` for $q_t = \mathcal{N}(0, 1 + e^{-2t})$
  and $p = \mathcal{N}(0, 1)$, verifying Equations (4) and (6) and strict dissipation `< 0`.

## Source correspondence

* Section 3 (``, lines 304–354):
  * Line 318 (first variation): `hasDerivAt_relativeEntropyFunctional_perturbation_gaussianMixture`.
  * Equations (4), (6) (``, ``):
    `continuityEq_energyDissipation_gaussian1D`.
  * Equations (7), (8) (``, ``):
    `isParticleFlowTrajectory_gaussianDensity1D_nondegenerate`.
-/

public section

open Real MeasureTheory Filter Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2110_02787

/-! ### 1. Non-degenerate 1D Gaussian particle flow trajectory -/

section ParticleFlowWitness

private lemma velocityVectorField_gaussianDensity1D_0_1_2 (y : ℝ) :
    velocityVectorField (gaussianDensity1D 0 1) (gaussianDensity1D 0 2) y = -y / 2 := by
  rw [velocityVectorField_def, gradient_eq_deriv']
  have hfun : (fun z ↦ Real.log (gaussianDensity1D 0 1 z / gaussianDensity1D 0 2 z)) =
      fun z ↦ Real.log ((Real.sqrt (2 * Real.pi * 1))⁻¹ / (Real.sqrt (2 * Real.pi * 2))⁻¹) -
        z ^ 2 / 4 := by
    ext z
    have hdiv : gaussianDensity1D 0 1 z / gaussianDensity1D 0 2 z =
        ((Real.sqrt (2 * Real.pi * 1))⁻¹ / (Real.sqrt (2 * Real.pi * 2))⁻¹) *
          Real.exp (-z ^ 2 / 4) := by
      rw [gaussianDensity1D_apply, gaussianDensity1D_apply, mul_div_mul_comm, ← Real.exp_sub]
      congr 2; ring
    rw [hdiv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hfun]
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 4) (y / 2) y := by
    convert (hasDerivAt_pow 2 y).div_const (4 : ℝ) using 1; ring
  exact (by convert (hasDerivAt_const y _).sub hsq using 1; ring : HasDerivAt _ (-y / 2) y).deriv

/-- **Non-degenerate Section 3 particle flow trajectory on 1D Gaussians** (Equations 7–8):
for $p = \mathcal{N}(0, 1)$ and $q = \mathcal{N}(0, 2)$, the velocity field is $\mathbf{v}(y) =
-y/2$
($\mathbf{v}(1) = -1/2$), and $X_t = x_0 e^{-t/2}$ satisfies `IsParticleFlowTrajectory`. -/
theorem isParticleFlowTrajectory_gaussianDensity1D_nondegenerate (x₀ : ℝ) :
    IsParticleFlowTrajectory
        (fun _ y ↦ velocityVectorField (gaussianDensity1D 0 1) (gaussianDensity1D 0 2) y)
        (fun t ↦ x₀ * Real.exp (-t / 2)) ∧
      velocityVectorField (gaussianDensity1D 0 1) (gaussianDensity1D 0 2) 1 = -1 / 2 := by
  rw [isParticleFlowTrajectory_def]
  refine ⟨fun t _ ↦ ?_, by rw [velocityVectorField_gaussianDensity1D_0_1_2]⟩
  rw [velocityVectorField_gaussianDensity1D_0_1_2]
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := by
    simpa using (hasDerivAt_id t).neg.div_const (2 : ℝ)
  convert hlin.exp.const_mul x₀ using 1; ring

end ParticleFlowWitness

/-! ### 2. First-variation Gâteaux derivative on a bimodal Gaussian mixture -/

section FirstVariationWitness

private lemma continuous_gaussianDensity1D (m σSq : ℝ) : Continuous (gaussianDensity1D m σSq) := by
  rw [gaussianDensity1D_def]; fun_prop

private noncomputable def qMix (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianDensity1D 1 1 x + (1 / 2 : ℝ) * gaussianDensity1D (-1) 1 x

private lemma gaussianDensity1D_neg1_div_1 (x : ℝ) :
    gaussianDensity1D (-1) 1 x / gaussianDensity1D 1 1 x = Real.exp (-2 * x) := by
  have hc : (Real.sqrt (2 * Real.pi * 1))⁻¹ ≠ 0 := by positivity
  rw [gaussianDensity1D_apply, gaussianDensity1D_apply, mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1; ring

private lemma qMix_perturbation_bounds {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (x : ℝ) :
    (1 / 2 : ℝ) * qMix x ≤ qMix x + ε * (gaussianDensity1D 1 1 x - qMix x) ∧
      qMix x + ε * (gaussianDensity1D 1 1 x - qMix x) ≤ (3 / 2 : ℝ) * qMix x := by
  rw [show qMix x + ε * (gaussianDensity1D 1 1 x - qMix x) =
    ((1 + ε) / 2) * gaussianDensity1D 1 1 x + ((1 - ε) / 2) * gaussianDensity1D (-1) 1 x by
      dsimp [qMix]; ring]
  dsimp [qMix]
  have hp := gaussianDensity1D_pos (m := 1) (σSq := 1) (by norm_num) x
  have hr := gaussianDensity1D_pos (m := -1) (σSq := 1) (by norm_num) x
  rcases hε with ⟨h1, h2⟩; constructor <;> nlinarith

private lemma abs_log_qMix_perturbation_le {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (x : ℝ) :
    |Real.log ((qMix x + ε * (gaussianDensity1D 1 1 x - qMix x)) / gaussianDensity1D 1 1 x)| ≤
      3 + 2 * |x| := by
  set p := gaussianDensity1D 1 1
  set qε := qMix x + ε * (p x - qMix x)
  have hp : 0 < p x := gaussianDensity1D_pos (by norm_num) x
  have hbnd := qMix_perturbation_bounds hε x
  have hqx_div : qMix x / p x = (1 + Real.exp (-2 * x)) / 2 := by
    dsimp [qMix, p]
    rw [add_div, mul_div_assoc, div_self hp.ne', mul_one, mul_div_assoc,
      gaussianDensity1D_neg1_div_1]
    ring
  have hqx_lb : (1 / 2 : ℝ) ≤ qMix x / p x := by rw [hqx_div]; linarith [Real.exp_pos (-2 * x)]
  have hqx_ub : qMix x / p x ≤ Real.exp (2 * |x|) := by
    rw [hqx_div]
    have h1 : (1 : ℝ) ≤ Real.exp (2 * |x|) := Real.one_le_exp (by positivity)
    have h2 : Real.exp (-2 * x) ≤ Real.exp (2 * |x|) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs x])
    linarith
  have hratio_lb : (1 / 4 : ℝ) ≤ qε / p x := by
    have h1 := div_le_div_of_nonneg_right hbnd.1 hp.le
    rw [mul_div_assoc] at h1; linarith
  have hratio_ub : qε / p x ≤ Real.exp (1 / 2 + 2 * |x|) := by
    have h1 := div_le_div_of_nonneg_right hbnd.2 hp.le
    rw [mul_div_assoc] at h1
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h2 := mul_le_mul h32 hqx_ub (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add] at h2; exact h1.trans h2
  have hratio_pos : 0 < qε / p x := by linarith
  have hlog_ub : Real.log (qε / p x) ≤ 3 + 2 * |x| := by
    have h1 := (Real.log_le_log hratio_pos hratio_ub).trans_eq (Real.log_exp _)
    linarith [abs_nonneg x]
  have hlog_lb : -(3 + 2 * |x|) ≤ Real.log (qε / p x) := by
    have hinv_le : (qε / p x)⁻¹ ≤ 4 := (inv_le_comm₀ hratio_pos (by norm_num)).mpr (by linarith)
    have h1 := Real.log_le_log (inv_pos.mpr hratio_pos) hinv_le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    rw [Real.log_inv] at h1; linarith [abs_nonneg x]
  exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩

private lemma integrable_abs_mul_gaussianDensity1D (m : ℝ) :
    Integrable (fun x : ℝ ↦ |x| * gaussianDensity1D m 1 x) volume := by
  refine (integrable_mul_gaussianDensity1D m (σSq := 1) (by norm_num)).norm.congr
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < gaussianDensity1D m 1 x := gaussianDensity1D_pos (by norm_num) x
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]

/-- **Joint non-vacuity of the Section 3 first-variation Gâteaux derivative** on a bimodal 1D
Gaussian mixture: for $p = \mathcal{N}(1, 1)$, $r = \mathcal{N}(-1, 1)$,
$q = \frac{1}{2} p + \frac{1}{2} r$, and $h = p - q$, all hypotheses of
`hasDerivAt_relativeEntropyFunctional_perturbation` hold on $s = (-1/2, 1/2)$, yielding
integrability, `HasDerivAt` at $0$, and strict negativity $\int h \log(q/p) < 0$. -/
theorem hasDerivAt_relativeEntropyFunctional_perturbation_gaussianMixture :
    let p := gaussianDensity1D 1 1
    let r := gaussianDensity1D (-1) 1
    let q := fun x : ℝ ↦ (1 / 2 : ℝ) * p x + (1 / 2 : ℝ) * r x
    let h := fun x : ℝ ↦ p x - q x
    Integrable (fun x ↦ h x * firstVariation p q x) volume ∧
      HasDerivAt (fun ε ↦ relativeEntropyFunctional volume p (fun x ↦ q x + ε * h x))
        (∫ x, h x * firstVariation p q x) 0 ∧
      ∫ x, h x * firstVariation p q x < 0 := by
  intro p r q h
  rw [show q = qMix from rfl, show h = fun x ↦ p x - qMix x from rfl]
  let s : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let bound : ℝ → ℝ := fun x ↦ ((3 / 2 : ℝ) * p x + (1 / 2 : ℝ) * r x) * (4 + 2 * |x|)
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs0 : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
  have hp_pos : ∀ x, 0 < p x := fun x ↦ gaussianDensity1D_pos (by norm_num) x
  have hr_pos : ∀ x, 0 < r x := fun x ↦ gaussianDensity1D_pos (by norm_num) x
  have hq_pos : ∀ x, 0 < qMix x := fun x ↦ by dsimp [qMix]; linarith [hp_pos x, hr_pos x]
  have hp_m : Measurable p := (continuous_gaussianDensity1D 1 1).measurable
  have hr_m : Measurable r := (continuous_gaussianDensity1D (-1) 1).measurable
  have hq_m : Measurable qMix := (hp_m.const_mul _).add (hr_m.const_mul _)
  have hh_m : Measurable (fun x ↦ p x - qMix x) := hp_m.sub hq_m
  have h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ (qMix x + ε * (p x - qMix x)) *
      Real.log ((qMix x + ε * (p x - qMix x)) / p x)) volume := Eventually.of_forall fun ε ↦
    ((hq_m.add (hh_m.const_mul ε)).mul
      (((hq_m.add (hh_m.const_mul ε)).div hp_m).log)).aestronglyMeasurable
  have h_bound_int : Integrable bound volume := by
    rw [show bound = fun x ↦ 6 * p x + 2 * r x + 3 * (|x| * p x) + (|x| * r x) from
      funext fun x ↦ by dsimp [bound]; ring]
    exact ((((integrable_gaussianDensity1D 1 (by norm_num)).const_mul 6).add
      ((integrable_gaussianDensity1D (-1) (by norm_num)).const_mul 2)).add
      ((integrable_abs_mul_gaussianDensity1D 1).const_mul 3)).add
      (integrable_abs_mul_gaussianDensity1D (-1))
  have h_bound : ∀ᵐ x, ∀ ε ∈ s,
      ‖(p x - qMix x) * (firstVariation p (fun y ↦ qMix y + ε * (p y - qMix y)) x + 1)‖ ≤
        bound x := ae_of_all _ fun x ε hε ↦ by
    have hh_abs : |p x - qMix x| ≤ (3 / 2 : ℝ) * p x + (1 / 2 : ℝ) * r x := by
      rw [show p x - qMix x = (1 / 2 : ℝ) * p x - (1 / 2 : ℝ) * r x by dsimp [qMix]; ring]
      have htri := abs_sub ((1 / 2 : ℝ) * p x) ((1 / 2 : ℝ) * r x)
      have h12 : (0 : ℝ) < 1 / 2 := by norm_num
      rw [abs_of_pos (mul_pos h12 (hp_pos x)), abs_of_pos (mul_pos h12 (hr_pos x))] at htri
      linarith [hp_pos x, hr_pos x]
    have hfv_abs : |firstVariation p (fun y ↦ qMix y + ε * (p y - qMix y)) x + 1| ≤
      4 + 2 * |x| := by
      rw [firstVariation_apply]
      have htri := abs_add_le (Real.log ((qMix x + ε * (p x - qMix x)) / p x)) 1
      rw [abs_one] at htri; linarith [abs_log_qMix_perturbation_le hε x]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hh_abs hfv_abs (abs_nonneg _) (by linarith [hp_pos x, hr_pos x])
  have h_int₀ : Integrable (fun x ↦ qMix x * Real.log (qMix x / p x)) volume :=
    h_bound_int.mono' (hq_m.mul ((hq_m.div hp_m).log)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have hlog0 : |Real.log (qMix x / p x)| ≤ 3 + 2 * |x| := by
        simpa [p] using abs_log_qMix_perturbation_le hs0 x
      have hq_le : qMix x ≤ (3 / 2 : ℝ) * p x + (1 / 2 : ℝ) * r x := by
        dsimp [qMix]; linarith [hp_pos x]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos x)]
      exact (mul_le_mul hq_le hlog0 (abs_nonneg _) (by linarith [hp_pos x, hr_pos x])).trans
        (by dsimp [bound]; nlinarith [hp_pos x, hr_pos x]))
  have h_deriv_meas : AEStronglyMeasurable
      (fun x ↦ (p x - qMix x) * (firstVariation p qMix x + 1)) volume := by
    have hfv : Measurable (firstVariation p qMix) := by
      rw [firstVariation_def]; exact (hq_m.div hp_m).log
    exact (hh_m.mul (hfv.add_const 1)).aestronglyMeasurable
  have hh_decomp : (fun x ↦ p x - qMix x) = fun x ↦ (1 / 2 : ℝ) * p x - (1 / 2 : ℝ) * r x :=
    funext fun x ↦ by dsimp [qMix]; ring
  have hh_int : Integrable (fun x ↦ p x - qMix x) volume := by
    rw [hh_decomp]; exact ((integrable_gaussianDensity1D 1 (by norm_num)).const_mul _).sub
      ((integrable_gaussianDensity1D (-1) (by norm_num)).const_mul _)
  have hh_zero : ∫ x, (p x - qMix x) = 0 := by
    rw [hh_decomp, integral_sub ((integrable_gaussianDensity1D 1 (by norm_num)).const_mul _)
      ((integrable_gaussianDensity1D (-1) (by norm_num)).const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianDensity1D 1 (by norm_num),
      integral_gaussianDensity1D (-1) (by norm_num)]; norm_num
  obtain ⟨hint_fv, hderiv⟩ := hasDerivAt_relativeEntropyFunctional_perturbation volume hs
    (ae_of_all _ hq_pos) (ae_of_all _ hp_pos) h_meas h_int₀ h_deriv_meas
    (ae_of_all _ fun x ε hε ↦ by linarith [(qMix_perturbation_bounds hε x).1, hq_pos x])
    h_bound h_bound_int hh_zero hh_int
  refine ⟨hint_fv, hderiv, ?_⟩
  let g : ℝ → ℝ := fun x ↦ -((p x - qMix x) * firstVariation p qMix x)
  have hg_eq (x : ℝ) : g x = p x * ((qMix x / p x - 1) * Real.log (qMix x / p x)) := by
    have hdiff : -(p x - qMix x) = p x * (qMix x / p x - 1) := by
      rw [mul_sub, mul_div_cancel₀ _ (hp_pos x).ne', mul_one]; ring
    dsimp [g]; rw [firstVariation_apply, ← neg_mul, hdiff, mul_assoc]
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    rw [hg_eq]; have ht := div_pos (hq_pos x) (hp_pos x)
    refine mul_nonneg (hp_pos x).le ?_
    rcases le_total 1 (qMix x / p x) with h1 | h1
    · exact mul_nonneg (sub_nonneg.mpr h1) (Real.log_nonneg h1)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (Real.log_nonpos ht.le h1)
  have hg_pos_ne {x : ℝ} (hx : x ≠ 0) : 0 < g x := by
    rw [hg_eq]; have ht := div_pos (hq_pos x) (hp_pos x)
    refine mul_pos (hp_pos x) ?_
    have hne : qMix x / p x ≠ 1 := fun heq ↦ by
      have hqx_div : qMix x / p x = (1 + Real.exp (-2 * x)) / 2 := by
        dsimp [qMix]; rw [add_div, mul_div_assoc, div_self (hp_pos x).ne', mul_one, mul_div_assoc,
          gaussianDensity1D_neg1_div_1]; ring
      rw [hqx_div] at heq
      have hexp1 : Real.exp (-2 * x) = 1 := by linarith
      exact hx (by linarith [Real.exp_injective (hexp1.trans Real.exp_zero.symm)])
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (Real.log_neg ht h1)
    · exact mul_pos (sub_pos.mpr h1) (Real.log_pos h1)
  have hg_int_pos : 0 < ∫ x, g x := by
    by_contra hle
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg) hint_fv.neg).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg hg_nonneg))
    have hp0 : p =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0, show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx0 hne
      simp only [Pi.zero_apply] at hx0; exact absurd (hg_pos_ne hne) (by linarith)
    have h1 := integral_gaussianDensity1D 1 (σSq := 1) (by norm_num)
    rw [integral_congr_ae hp0, integral_zero] at h1; norm_num at h1
  have hneg_eq : ∫ x, g x = - ∫ x, (p x - qMix x) * firstVariation p qMix x := integral_neg _
  linarith

end FirstVariationWitness

/-! ### 3. Continuity equation and energy dissipation on 1D Euclidean space -/

section ContinuityEqWitness

private noncomputable def euclid1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_euclid1EquivReal :
    MeasurePreserving euclid1EquivReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integrable_euclid1_of_poly_gauss {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hle : ∀ x, ‖f x‖ ≤ (1 + (x 0) ^ 2) ^ 2 * Real.exp (-(x 0) ^ 2 / 6)) :
    Integrable f volume := by
  have hint1 : Integrable (fun u : ℝ ↦ 576 * Real.exp (-u ^ 2 / 12)) volume := by
    rw [show (fun u : ℝ ↦ 576 * Real.exp (-u ^ 2 / 12)) =
      fun u : ℝ ↦ 576 * Real.exp (-(1 / 12 : ℝ) * u ^ 2) from funext fun u ↦ by ring_nf]
    exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hintE : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      576 * Real.exp (-(x 0) ^ 2 / 12)) volume :=
    (volume_preserving_euclid1EquivReal.integrable_comp_emb
      euclid1EquivReal.measurableEmbedding).mpr hint1
  refine hintE.mono' hf_meas (ae_of_all _ fun x ↦ ?_)
  have h1 : 1 + (x 0) ^ 2 ≤ 24 * Real.exp ((x 0) ^ 2 / 24) := by
    linarith [Real.add_one_le_exp ((x 0) ^ 2 / 24)]
  have hsq : (1 + (x 0) ^ 2) ^ 2 ≤ 576 * Real.exp ((x 0) ^ 2 / 12) := by
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have hexp : (Real.exp ((x 0) ^ 2 / 24)) ^ 2 = Real.exp ((x 0) ^ 2 / 12) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [hexp]
  have h3 : (1 + (x 0) ^ 2) ^ 2 * Real.exp (-(x 0) ^ 2 / 6) ≤
      576 * Real.exp (-(x 0) ^ 2 / 12) := by
    calc (1 + (x 0) ^ 2) ^ 2 * Real.exp (-(x 0) ^ 2 / 6)
        ≤ 576 * Real.exp ((x 0) ^ 2 / 12) * Real.exp (-(x 0) ^ 2 / 6) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = 576 * Real.exp (-(x 0) ^ 2 / 12) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith [hle x, h3]

private noncomputable def varFlow (t : ℝ) : ℝ := 1 + Real.exp (-2 * t)

private lemma varFlow_pos (t : ℝ) : 0 < varFlow t := by
  dsimp [varFlow]; linarith [Real.exp_pos (-2 * t)]

private lemma varFlow_bounds {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :
    1 < varFlow r ∧ varFlow r < 3 := by
  refine ⟨by dsimp [varFlow]; linarith [Real.exp_pos (-2 * r)], ?_⟩
  have hexp_lt : Real.exp (-2 * r) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by linarith [hr.1])
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos (1 / 2)).le
  have h1 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  dsimp [varFlow]; linarith

private lemma hasDerivAt_gaussianDensity1D_varFlow (u t : ℝ) :
    HasDerivAt (fun r ↦ gaussianDensity1D 0 (varFlow r) u)
      (gaussianDensity1D 0 (varFlow t) u * ((varFlow t)⁻¹ - 1) * (u ^ 2 / varFlow t - 1)) t := by
  have hv_pos := varFlow_pos t
  have h2pi_pos : 0 < 2 * Real.pi * varFlow t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * varFlow t) := Real.sqrt_pos.mpr h2pi_pos
  have hv_d : HasDerivAt varFlow (2 * (1 - varFlow t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    change HasDerivAt (fun s ↦ 1 + Real.exp (-2 * s)) _ t
    convert (hasDerivAt_const t (1 : ℝ)).add hlin.exp using 1; dsimp [varFlow]; ring
  have hinv := ((hasDerivAt_sqrt h2pi_pos.ne').comp t (hv_d.const_mul (2 * Real.pi))).inv
    hsqrt_pos.ne'
  have hexp := ((hasDerivAt_const t (-u ^ 2)).div (hv_d.const_mul 2) (by positivity)).exp
  have hprod : HasDerivAt (fun r ↦ (Real.sqrt (2 * Real.pi * varFlow r))⁻¹ *
      Real.exp (-u ^ 2 / (2 * varFlow r))) _ t := hinv.mul hexp
  rw [show (fun r ↦ gaussianDensity1D 0 (varFlow r) u) = fun r ↦
    (Real.sqrt (2 * Real.pi * varFlow r))⁻¹ * Real.exp (-u ^ 2 / (2 * varFlow r)) from
      funext fun r ↦ by rw [gaussianDensity1D_apply, sub_zero]]
  convert hprod using 1
  rw [gaussianDensity1D_apply, sub_zero]
  have hsq : Real.sqrt (2 * Real.pi * varFlow t) ^ 2 = 2 * Real.pi * varFlow t :=
    Real.sq_sqrt h2pi_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv_ne : varFlow t ≠ 0 := hv_pos.ne'
  have hsqrt_ne : Real.sqrt (2 * Real.pi * varFlow t) ≠ 0 := hsqrt_pos.ne'
  dsimp only [Function.comp_def, Pi.div_apply, Pi.inv_apply]
  rw [inv_eq_one_div]; field_simp [hpi_ne, hv_ne, hsqrt_ne]; rw [hsq]; ring

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) e0Vec
private lemma coord0CLM_apply (y : EuclideanSpace ℝ (Fin 1)) : coord0CLM y = y 0 := by
  rw [coord0CLM, InnerProductSpace.toDual_apply_apply, e0Vec, EuclideanSpace.basisFun_inner]
private lemma e0Vec_apply_zero : e0Vec 0 = 1 := by simp [e0Vec, EuclideanSpace.basisFun_apply]
private lemma inner_smul_e0Vec (c : ℝ) : inner ℝ (c • e0Vec) e0Vec = c := by
  rw [inner_smul_left, e0Vec, EuclideanSpace.basisFun_inner, ← e0Vec, e0Vec_apply_zero,
    mul_one, starRingEnd_apply, star_trivial]
private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) coord0CLM x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = coord0CLM from
    funext fun y ↦ (coord0CLM_apply y).symm]; exact coord0CLM.hasFDerivAt

private noncomputable def pGauss (x : EuclideanSpace ℝ (Fin 1)) : ℝ := gaussianDensity1D 0 1 (x 0)
private noncomputable def qGauss (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianDensity1D 0 (varFlow t) (x 0)
private noncomputable def qGauss' (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  qGauss t x * ((varFlow t)⁻¹ - 1) * ((x 0) ^ 2 / varFlow t - 1)

private lemma firstVariation_qGauss (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    firstVariation pGauss (qGauss t) x =
      -(1 / 2 : ℝ) * Real.log (varFlow t) + ((1 - (varFlow t)⁻¹) / 2) * (x 0) ^ 2 := by
  have hv := varFlow_pos t
  have h2pi1 : 0 < 2 * Real.pi * 1 := by positivity
  have hc1_ne : (Real.sqrt (2 * Real.pi * 1))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h2pi1).ne'
  rw [firstVariation_apply, qGauss, pGauss, gaussianDensity1D_apply, gaussianDensity1D_apply]
  simp only [sub_zero]
  have hsqrt : Real.sqrt (2 * Real.pi * varFlow t) =
    Real.sqrt (2 * Real.pi * 1) * Real.sqrt (varFlow t) := by
    rw [← Real.sqrt_mul h2pi1.le]; congr 1; ring
  have hdiv : ((Real.sqrt (2 * Real.pi * varFlow t))⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * varFlow t))) /
      ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * 1))) =
      (Real.sqrt (varFlow t))⁻¹ * Real.exp (((1 - (varFlow t)⁻¹) / 2) * (x 0) ^ 2) := by
    have h1 := (Real.sqrt_pos.mpr hv).ne'
    have h2 := (Real.exp_pos (-(x 0) ^ 2 / (2 * 1))).ne'
    have h_s : ((Real.sqrt (2 * Real.pi * varFlow t))⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * varFlow t))) /
        ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * 1))) =
        (Real.sqrt (varFlow t))⁻¹ * (Real.exp (-(x 0) ^ 2 / (2 * varFlow t)) /
          Real.exp (-(x 0) ^ 2 / (2 * 1))) := by
      rw [hsqrt, mul_inv]; field_simp [hc1_ne, h1, h2]
    rw [h_s, ← Real.exp_sub]; congr 2
    have hv_ne := hv.ne'; rw [inv_eq_one_div]; field_simp; ring
  rw [hdiv, Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr hv)).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt hv.le, Real.log_exp]; ring

private lemma hasFDerivAt_firstVariation_qGauss (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (firstVariation pGauss (qGauss t)) (((1 - (varFlow t)⁻¹) * x 0) • coord0CLM) x := by
  rw [show firstVariation pGauss (qGauss t) =
    fun y ↦ -(1 / 2 : ℝ) * Real.log (varFlow t) + ((1 - (varFlow t)⁻¹) / 2) * (y 0) ^ 2 from
      funext (firstVariation_qGauss t)]
  have h1d : HasDerivAt
      (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log (varFlow t) + ((1 - (varFlow t)⁻¹) / 2) * u ^ 2)
      ((1 - (varFlow t)⁻¹) * x 0) (x 0) := by
    convert (hasDerivAt_const (x 0) _).add
      ((hasDerivAt_pow 2 (x 0)).const_mul ((1 - (varFlow t)⁻¹) / 2)) using 1; ring
  exact (h1d.comp_hasFDerivAt x (hasFDerivAt_coord0 x) : HasFDerivAt (_ ∘ _) _ x)

private lemma wassersteinGradVec_qGauss (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    wassersteinGradVec pGauss (qGauss t) x = ((1 - (varFlow t)⁻¹) * x 0) • e0Vec := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [toDual_wassersteinGradVec, wassersteinGrad_def,
    (hasFDerivAt_firstVariation_qGauss t x).fderiv, map_smul, coord0CLM]

private lemma hasDerivAt_flux1D (t u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ gaussianDensity1D 0 (varFlow t) w * ((1 - (varFlow t)⁻¹) * w))
      (gaussianDensity1D 0 (varFlow t) u * ((varFlow t)⁻¹ - 1) * (u ^ 2 / varFlow t - 1)) u := by
  have hv := varFlow_pos t
  have harg : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (2 * varFlow t)) (-u / varFlow t) u := by
    convert ((hasDerivAt_pow 2 u).neg).div_const (2 * varFlow t) using 1
    have hv_ne := hv.ne'; field_simp; ring
  have hdens : HasDerivAt (gaussianDensity1D 0 (varFlow t))
      (gaussianDensity1D 0 (varFlow t) u * (-u / varFlow t)) u := by
    rw [show gaussianDensity1D 0 (varFlow t) =
      fun w ↦ (Real.sqrt (2 * Real.pi * varFlow t))⁻¹ * Real.exp (-w ^ 2 / (2 * varFlow t)) from
        funext fun w ↦ by rw [gaussianDensity1D_apply, sub_zero]]
    convert (harg.exp).const_mul (Real.sqrt (2 * Real.pi * varFlow t))⁻¹ using 1; dsimp only; ring
  have hlin : HasDerivAt (fun w : ℝ ↦ (1 - (varFlow t)⁻¹) * w) (1 - (varFlow t)⁻¹) u := by
    simpa using (hasDerivAt_id u).const_mul (1 - (varFlow t)⁻¹)
  convert hdens.mul hlin using 1; have hv_ne := hv.ne'; rw [inv_eq_one_div]; field_simp; ring

private lemma hasFDerivAt_flux_qGauss (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y ↦ qGauss t y • wassersteinGradVec pGauss (qGauss t) y)
      (((qGauss' t x) • coord0CLM).smulRight e0Vec) x := by
  rw [show (fun y ↦ qGauss t y • wassersteinGradVec pGauss (qGauss t) y) =
    fun y ↦ (gaussianDensity1D 0 (varFlow t) (y 0) * ((1 - (varFlow t)⁻¹) * y 0)) • e0Vec from
      funext fun y ↦ by rw [wassersteinGradVec_qGauss, qGauss, smul_smul]]
  exact ((hasDerivAt_flux1D t (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord0 x) :
    HasFDerivAt (_ ∘ _) _ x).smul_const e0Vec

private lemma qGauss_le_exp6 {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (x : EuclideanSpace ℝ (Fin 1)) : qGauss r x ≤ Real.exp (-(x 0) ^ 2 / 6) := by
  rcases varFlow_bounds hr with ⟨hv1, hv3⟩
  have hc_le : (Real.sqrt (2 * Real.pi * varFlow r))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hexp_le : Real.exp (-(x 0) ^ 2 / (2 * varFlow r)) ≤ Real.exp (-(x 0) ^ 2 / 6) := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [qGauss, gaussianDensity1D_apply, sub_zero]
  simpa only [one_mul] using mul_le_mul hc_le hexp_le (Real.exp_pos _).le (by norm_num)

private lemma fv_qGauss_le {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (x : EuclideanSpace ℝ (Fin 1)) : |firstVariation pGauss (qGauss r) x| ≤ 1 + (x 0) ^ 2 := by
  rcases varFlow_bounds hr with ⟨hv1, _⟩
  rw [firstVariation_qGauss]
  have hlog_le : Real.log (varFlow r) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (varFlow_pos r)]
  have hc_abs : |-(1 / 2 : ℝ) * Real.log (varFlow r)| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_nonneg (Real.log_nonneg hv1.le)]; linarith
  have hcoef_nn : 0 ≤ (1 - (varFlow r)⁻¹) / 2 := by linarith [inv_le_one_of_one_le₀ hv1.le]
  have hcoef_le : (1 - (varFlow r)⁻¹) / 2 ≤ 1 / 2 := by linarith [inv_pos.mpr (varFlow_pos r)]
  have hsq_abs : |((1 - (varFlow r)⁻¹) / 2) * (x 0) ^ 2| ≤ (x 0) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hcoef_nn, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (x 0)]
  exact (abs_add_le _ _).trans (add_le_add hc_abs hsq_abs)

private lemma qGauss'_le {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (x : EuclideanSpace ℝ (Fin 1)) :
    |qGauss' r x| ≤ (1 + (x 0) ^ 2) * Real.exp (-(x 0) ^ 2 / 6) := by
  rcases varFlow_bounds hr with ⟨hv1, _⟩
  have hc1 : |(varFlow r)⁻¹ - 1| ≤ 1 := by
    have := inv_pos.mpr (varFlow_pos r); have := inv_le_one_of_one_le₀ hv1.le
    rw [abs_of_nonpos (by linarith)]; linarith
  have hc2 : |(x 0) ^ 2 / varFlow r - 1| ≤ 1 + (x 0) ^ 2 := by
    have h1 := div_nonneg (sq_nonneg (x 0)) (varFlow_pos r).le
    have h2 := div_le_self (sq_nonneg (x 0)) hv1.le
    have htri := abs_sub ((x 0) ^ 2 / varFlow r) 1
    rw [abs_of_nonneg h1, abs_one] at htri; linarith
  rw [qGauss', qGauss, abs_mul, abs_mul,
    abs_of_pos (gaussianDensity1D_pos (m := 0) (varFlow_pos r) (x 0))]
  have h1 := mul_le_mul (qGauss_le_exp6 hr x) hc1 (abs_nonneg _) (Real.exp_pos _).le
  rw [mul_one] at h1
  exact (mul_le_mul h1 hc2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- **Joint non-vacuity of the Section 3 continuity equation and energy dissipation theorem**
(Equations 4 and 6) on `EuclideanSpace ℝ (Fin 1)`: for $p(x) = f(x_0; 0, 1)$ and
$q_t(x) = f(x_0; 0, 1 + e^{-2t})$, `IsRelativeEntropyContinuityEq p q q' 0` holds, the time
derivative $\partial_t \mathcal{F}[q_t]|_{t=0}$ equals `energyDissipationRate volume p (q 0)`,
and `energyDissipationRate volume p (q 0) < 0`. -/
theorem continuityEq_energyDissipation_gaussian1D :
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ gaussianDensity1D 0 1 (x 0)
    let v : ℝ → ℝ := fun t ↦ 1 + Real.exp (-2 * t)
    let q : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ gaussianDensity1D 0 (v t) (x 0)
    let q' : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t x ↦ q t x * ((v t)⁻¹ - 1) * ((x 0) ^ 2 / v t - 1)
    IsRelativeEntropyContinuityEq p q q' 0 ∧
      HasDerivAt (fun r ↦ relativeEntropyFunctional volume p (q r))
        (energyDissipationRate volume p (q 0)) 0 ∧
      deriv (fun r ↦ relativeEntropyFunctional volume p (q r)) 0 =
        energyDissipationRate volume p (q 0) ∧
      energyDissipationRate volume p (q 0) < 0 := by
  intro p v q q'
  rw [show p = pGauss from rfl, show q = qGauss from rfl, show q' = qGauss' from rfl]
  have hp_pos : ∀ x, 0 < pGauss x := fun x ↦ gaussianDensity1D_pos (by norm_num) (x 0)
  have hq_pos_all : ∀ r x, 0 < qGauss r x := fun r x ↦ gaussianDensity1D_pos (varFlow_pos r) (x 0)
  have hq_pos : ∀ x, 0 < qGauss 0 x := hq_pos_all 0
  have hv0 : varFlow 0 = 2 := by dsimp [varFlow]; norm_num
  have h_flux_inner : ∀ x, inner ℝ (qGauss 0 x • wassersteinGradVec pGauss (qGauss 0) x) e0Vec =
      qGauss 0 x * (1 / 2 * x 0) := fun x ↦ by
    rw [wassersteinGradVec_qGauss, smul_smul, inner_smul_e0Vec, hv0]; norm_num
  have h_fderiv_flux : ∀ x, inner ℝ (fderiv ℝ (fun y ↦ qGauss 0 y •
      wassersteinGradVec pGauss (qGauss 0) y) x e0Vec) e0Vec = qGauss' 0 x := fun x ↦ by
    rw [(hasFDerivAt_flux_qGauss 0 x).fderiv, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
      Pi.smul_apply, coord0CLM_apply, e0Vec_apply_zero, smul_eq_mul, mul_one, inner_smul_e0Vec]
  have h_fderiv_fv : ∀ x, fderiv ℝ (firstVariation pGauss (qGauss 0)) x e0Vec = 1 / 2 * x 0 :=
    fun x ↦ by rw [(hasFDerivAt_firstVariation_qGauss 0 x).fderiv, FunLike.coe_smul,
      Pi.smul_apply, coord0CLM_apply, e0Vec_apply_zero, smul_eq_mul, mul_one, hv0]; norm_num
  have hcont : IsRelativeEntropyContinuityEq pGauss qGauss qGauss' 0 := by
    rw [isRelativeEntropyContinuityEq_def]
    refine ⟨fun x ↦ hasDerivAt_gaussianDensity1D_varFlow (x 0) 0, fun x ↦ ?_⟩
    rw [divergence_eq_sum_inner_fderiv, Fin.sum_univ_one]
    exact (h_fderiv_flux x).symm
  let s : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs0 : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
  have hcoord_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = coord0CLM from
      funext fun y ↦ (coord0CLM_apply y).symm]; exact coord0CLM.continuous
  have hq_cont : ∀ r, Continuous (qGauss r) := fun r ↦
    (continuous_gaussianDensity1D 0 (varFlow r)).comp hcoord_cont
  have hp_cont : Continuous pGauss := (continuous_gaussianDensity1D 0 1).comp hcoord_cont
  have hq'_cont : Continuous (qGauss' 0) :=
    ((hq_cont 0).mul continuous_const).mul (((hcoord_cont.pow 2).div_const _).sub continuous_const)
  have hfv_cont : Continuous (firstVariation pGauss (qGauss 0)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_firstVariation_qGauss 0 x).continuousAt
  have h_meas : ∀ᶠ r in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ qGauss r x * Real.log (qGauss r x / pGauss x)) volume :=
    Eventually.of_forall fun r ↦ ((hq_cont r).measurable.mul
      (((hq_cont r).measurable.div hp_cont.measurable).log)).aestronglyMeasurable
  have h_bound_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      2 * ((1 + (x 0) ^ 2) ^ 2 * Real.exp (-(x 0) ^ 2 / 6))) volume :=
    (integrable_euclid1_of_poly_gauss (by fun_prop) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]).const_mul 2
  have h_bound : ∀ᵐ x, ∀ r ∈ s, ‖qGauss' r x * (firstVariation pGauss (qGauss r) x + 1)‖ ≤
      2 * ((1 + (x 0) ^ 2) ^ 2 * Real.exp (-(x 0) ^ 2 / 6)) := ae_of_all _ fun x r hr ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |firstVariation pGauss (qGauss r) x + 1| ≤ 2 * (1 + (x 0) ^ 2) := by
      have htri := abs_add_le (firstVariation pGauss (qGauss r) x) 1
      rw [abs_one] at htri; linarith [fv_qGauss_le hr x, sq_nonneg (x 0)]
    linarith [mul_le_mul (qGauss'_le hr x) h2 (abs_nonneg _) (by positivity)]
  have h_int_t : Integrable (fun x ↦ qGauss 0 x * Real.log (qGauss 0 x / pGauss x)) volume :=
    integrable_euclid1_of_poly_gauss ((hq_cont 0).measurable.mul
      (((hq_cont 0).measurable.div hp_cont.measurable).log)).aestronglyMeasurable fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos x)]
      have h1 : |Real.log (qGauss 0 x / pGauss x)| ≤ 1 + (x 0) ^ 2 := by
        simpa [firstVariation_apply] using fv_qGauss_le hs0 x
      have hsq : 1 + (x 0) ^ 2 ≤ (1 + (x 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 0)]
      exact ((mul_le_mul (qGauss_le_exp6 hs0 x) h1 (abs_nonneg _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)).trans_eq (by ring)
  have hq'_int : Integrable (qGauss' 0) volume :=
    integrable_euclid1_of_poly_gauss hq'_cont.aestronglyMeasurable fun x ↦ by
      rw [Real.norm_eq_abs]
      have hsq : 1 + (x 0) ^ 2 ≤ (1 + (x 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 0)]
      exact (qGauss'_le hs0 x).trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)
  have h_prod_int : ∀ i : Fin 1, Integrable (fun x ↦
      inner ℝ (qGauss 0 x • wassersteinGradVec pGauss (qGauss 0) x)
        (EuclideanSpace.basisFun (Fin 1) ℝ i) * firstVariation pGauss (qGauss 0) x) volume := by
    intro i; fin_cases i
    change Integrable (fun x ↦ inner ℝ (qGauss 0 x • wassersteinGradVec pGauss (qGauss 0) x) e0Vec *
      firstVariation pGauss (qGauss 0) x) volume
    simp_rw [h_flux_inner]
    refine integrable_euclid1_of_poly_gauss
      (((hq_cont 0).mul (hcoord_cont.const_mul _)).mul hfv_cont).aestronglyMeasurable fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hq_pos x)]
    have hlin : |1 / 2 * x 0| ≤ 1 + (x 0) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [sq_abs (x 0)]
    exact (mul_le_mul (mul_le_mul (qGauss_le_exp6 hs0 x) hlin (abs_nonneg _) (Real.exp_pos _).le)
      (fv_qGauss_le hs0 x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h_div_int : ∀ i : Fin 1, Integrable (fun x ↦
      inner ℝ (fderiv ℝ (fun y ↦ qGauss 0 y • wassersteinGradVec pGauss (qGauss 0) y) x
        (EuclideanSpace.basisFun (Fin 1) ℝ i))
        (EuclideanSpace.basisFun (Fin 1) ℝ i) * firstVariation pGauss (qGauss 0) x) volume := by
    intro i; fin_cases i
    change Integrable (fun x ↦ inner ℝ (fderiv ℝ (fun y ↦ qGauss 0 y •
      wassersteinGradVec pGauss (qGauss 0) y) x e0Vec) e0Vec *
      firstVariation pGauss (qGauss 0) x) volume
    simp_rw [h_fderiv_flux]
    refine integrable_euclid1_of_poly_gauss (hq'_cont.mul hfv_cont).aestronglyMeasurable fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (qGauss'_le hs0 x) (fv_qGauss_le hs0 x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h_grad_int : ∀ i : Fin 1, Integrable (fun x ↦
      inner ℝ (qGauss 0 x • wassersteinGradVec pGauss (qGauss 0) x)
        (EuclideanSpace.basisFun (Fin 1) ℝ i) * fderiv ℝ (firstVariation pGauss (qGauss 0)) x
          (EuclideanSpace.basisFun (Fin 1) ℝ i)) volume := by
    intro i; fin_cases i
    change Integrable (fun x ↦ inner ℝ (qGauss 0 x • wassersteinGradVec pGauss (qGauss 0) x) e0Vec *
      fderiv ℝ (firstVariation pGauss (qGauss 0)) x e0Vec) volume
    simp_rw [h_flux_inner, h_fderiv_fv]
    refine integrable_euclid1_of_poly_gauss
      (((hq_cont 0).mul (hcoord_cont.const_mul (1 / 2))).mul
        (hcoord_cont.const_mul (1 / 2))).aestronglyMeasurable fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hq_pos x), mul_assoc, ← abs_mul]
    have hsq_le : |1 / 2 * x 0 * (1 / 2 * x 0)| ≤ (1 + (x 0) ^ 2) ^ 2 := by
      rw [show 1 / 2 * x 0 * (1 / 2 * x 0) = (x 0) ^ 2 / 4 by ring, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (x 0)]
    exact (mul_le_mul (qGauss_le_exp6 hs0 x) hsq_le (abs_nonneg _) (Real.exp_pos _).le).trans_eq
      (by ring)
  have hq'_zero : ∫ x, qGauss' 0 x = 0 := by
    let g1 : ℝ → ℝ := fun u ↦ gaussianDensity1D 0 (varFlow 0) u * ((1 - (varFlow 0)⁻¹) * u)
    let g1' : ℝ → ℝ := fun u ↦
      gaussianDensity1D 0 (varFlow 0) u * ((varFlow 0)⁻¹ - 1) * (u ^ 2 / varFlow 0 - 1)
    have hg1_int : Integrable g1 volume := by
      rw [show g1 = fun u ↦ (1 - (varFlow 0)⁻¹) * (u * gaussianDensity1D 0 (varFlow 0) u) from
        funext fun u ↦ by dsimp [g1]; ring]
      exact (integrable_mul_gaussianDensity1D 0 (varFlow_pos 0)).const_mul _
    have hg1'_int : Integrable g1' volume :=
      (volume_preserving_euclid1EquivReal.symm.integrable_comp_emb
        euclid1EquivReal.symm.measurableEmbedding).mpr hq'_int
    have hibp1 := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun u _ ↦ hasDerivAt_flux1D 0 u) (fun u _ ↦ hasDerivAt_const u (1 : ℝ))
      ((integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun u ↦ (mul_zero (g1 u)).symm))
      (hg1'_int.congr (ae_of_all _ fun u ↦ (mul_one (g1' u)).symm))
      (hg1_int.congr (ae_of_all _ fun u ↦ (mul_one (g1 u)).symm))
    have h1d_zero : ∫ u : ℝ, g1' u = 0 := by
      have h0 : ∫ x : ℝ, g1 x * 0 = 0 := by simp
      have h1 : (∫ x : ℝ, g1' x * 1) = ∫ u : ℝ, g1' u := by simp only [mul_one]
      rw [h0, h1] at hibp1; linarith
    rw [show qGauss' 0 = fun x ↦ g1' (euclid1EquivReal x) from funext fun _ ↦ rfl,
      volume_preserving_euclid1EquivReal.integral_comp' g1', h1d_zero]
  have hF_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ qGauss 0 y •
      wassersteinGradVec pGauss (qGauss 0) y) x :=
        fun x ↦ (hasFDerivAt_flux_qGauss 0 x).differentiableAt
  have hφ_diff : ∀ x, DifferentiableAt ℝ (firstVariation pGauss (qGauss 0)) x := fun x ↦
    (hasFDerivAt_firstVariation_qGauss 0 x).differentiableAt
  have h_deriv_meas : AEStronglyMeasurable
      (fun x ↦ qGauss' 0 x * (firstVariation pGauss (qGauss 0) x + 1)) volume :=
    (hq'_cont.mul (hfv_cont.add continuous_const)).aestronglyMeasurable
  have h_pos_nhds : ∀ᵐ x, ∀ r ∈ s, 0 < qGauss r x := ae_of_all _ fun x r _ ↦ hq_pos_all r x
  have hq_deriv_nhds : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u ↦ qGauss u x) (qGauss' r x) r :=
    ae_of_all _ fun x r _ ↦ hasDerivAt_gaussianDensity1D_varFlow (x 0) r
  refine ⟨hcont,
    hasDerivAt_relativeEntropyFunctional_of_continuityEq hp_pos hq_pos hcont hs h_meas h_int_t
      h_deriv_meas h_pos_nhds hq_deriv_nhds h_bound h_bound_int hq'_zero hq'_int hF_diff hφ_diff
      h_prod_int h_div_int h_grad_int,
    deriv_relativeEntropyFunctional_of_continuityEq hp_pos hq_pos hcont hs h_meas h_int_t
      h_deriv_meas h_pos_nhds hq_deriv_nhds h_bound h_bound_int hq'_zero hq'_int hF_diff hφ_diff
      h_prod_int h_div_int h_grad_int, ?_⟩
  refine lt_of_le_of_ne (energyDissipationRate_nonpos (ae_of_all _ fun x ↦ (hq_pos x).le)) ?_
  intro hzero
  have hnorm_int : Integrable (fun x ↦ qGauss 0 x * ‖wassersteinGrad pGauss (qGauss 0) x‖ ^ 2)
      volume := by
    rw [show (fun x ↦ qGauss 0 x * ‖wassersteinGrad pGauss (qGauss 0) x‖ ^ 2) =
      fun x ↦ qGauss 0 x * (((1 - (varFlow 0)⁻¹) * x 0) ^ 2) from funext fun x ↦ by
        rw [← norm_wassersteinGradVec, wassersteinGradVec_qGauss, norm_smul, Real.norm_eq_abs,
          show ‖e0Vec‖ = 1 by rw [e0Vec, (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one],
          mul_one, sq_abs]]
    refine integrable_euclid1_of_poly_gauss
      ((hq_cont 0).mul ((hcoord_cont.const_mul _).pow 2)).aestronglyMeasurable fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos x), abs_of_nonneg (sq_nonneg _)]
    have hsq_le : ((1 - (varFlow 0)⁻¹) * x 0) ^ 2 ≤ (1 + (x 0) ^ 2) ^ 2 := by
      rw [hv0]; nlinarith [sq_nonneg (x 0)]
    exact (mul_le_mul (qGauss_le_exp6 hs0 x) hsq_le (sq_nonneg _) (Real.exp_pos _).le).trans_eq
      (by ring)
  have hae_x0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 1), x 0 = 0 := by
    filter_upwards [(energyDissipationRate_eq_zero_iff (ae_of_all _ hq_pos) hnorm_int).mp hzero]
      with x hx
    have h0 := h_fderiv_fv x
    rw [← wassersteinGrad_def, hx] at h0
    change (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) e0Vec = 1 / 2 * x 0 at h0
    linarith [show (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) e0Vec = 0 from rfl]
  have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 1), x 0 ≠ 0 := by
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin 1) | ¬ x 0 ≠ 0} = euclid1EquivReal ⁻¹' {0} from
      Set.ext fun x ↦ by simp [euclid1EquivReal],
      volume_preserving_euclid1EquivReal.measure_preimage
        (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet, Real.volume_singleton]
  have hp_int1 : ∫ x : EuclideanSpace ℝ (Fin 1), pGauss x = 1 :=
    (volume_preserving_euclid1EquivReal.integral_comp' (gaussianDensity1D 0 1)).trans
      (integral_gaussianDensity1D 0 (by norm_num))
  have hp0 : pGauss =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_x0, hae_ne] with x hx0 hne; exact absurd hx0 hne
  rw [integral_congr_ae hp0, integral_zero] at hp_int1; norm_num at hp_int1

end ContinuityEqWitness

end Papers.arxiv_2110_02787
