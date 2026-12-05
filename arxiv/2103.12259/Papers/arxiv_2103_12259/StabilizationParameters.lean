module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Periporomechanics Stabilization Parameters via Spherical Energy Equivalence

Formalizes the three-dimensional continuum derivation of the solid micromodulus $C_{3d}$ and the
hydraulic micro-conductivity $K_{p,3d}$ for stabilized nonlocal saturated poromechanics under
standard Lean axioms, modeled on `EuclideanSpace ℝ (Fin 3)`, open spherical horizons
`Metric.ball x δ` with Lebesgue measure `MeasureTheory.volume`, and real $3 \times 3$ strain/stress
tensors `Matrix (Fin 3) (Fin 3) ℝ` equipped with `Matrix.Norms.Frobenius` and
`Elasticity.isotropicElasticity`.

## Main declarations

- Spherical horizon integrals on $\mathbb{R}^3$:
  - `Papers.arxiv_2103_12259.integral_ball_fin_three_norm`,
    `Papers.arxiv_2103_12259.integral_ball_fin_three_norm_sub`:
    $\int_{B(0,\delta)} \|\xi\|\,dV = \pi \delta^4$ for $\delta \ge 0$.
  - `Papers.arxiv_2103_12259.integral_ball_fin_three_coord_mul_div_norm`:
    $\int_{B(0,\delta)} \frac{\xi_i \xi_j}{\|\xi\|}\,dV = \frac{\pi \delta^4}{3}\,\delta_{ij}$.
  - `Papers.arxiv_2103_12259.integral_ball_fin_three_inner_sq_div_norm`:
    $\int_{B(0,\delta)} \frac{\langle g, \xi \rangle^2}{\|\xi\|}\,dV =
    \frac{\pi \delta^4}{3}\|g\|^2$.
- Solid microelastic bond model and three-dimensional micromodulus $C_{3d}$:
  - `Papers.arxiv_2103_12259.solidBondPotential`,
    `Papers.arxiv_2103_12259.solidBondForceMag`,
    `Papers.arxiv_2103_12259.hasDerivAt_solidBondPotential`,
    `Papers.arxiv_2103_12259.solidPairwiseForce`,
    `Papers.arxiv_2103_12259.norm_solidPairwiseForce`.
  - `Papers.arxiv_2103_12259.peridynamicStrainEnergy`,
    `Papers.arxiv_2103_12259.peridynamicIsotropicEnergy`,
    `Papers.arxiv_2103_12259.peridynamicIsotropicEnergy_eq`.
  - `Papers.arxiv_2103_12259.classicalElasticEnergy`,
    `Papers.arxiv_2103_12259.classicalElasticEnergy_of_isSymm`,
    `Papers.arxiv_2103_12259.trace_isotropic_strain3D`,
    `Papers.arxiv_2103_12259.applyMatrix_isotropicElasticity_smul_one`,
    `Papers.arxiv_2103_12259.classicalElasticEnergy_smul_one`.
  - `Papers.arxiv_2103_12259.micromodulus3D`,
    `Papers.arxiv_2103_12259.micromodulus3D_pos`,
    `Papers.arxiv_2103_12259.peridynamicIsotropicEnergy_eq_classicalElasticEnergy_iff`,
    `Papers.arxiv_2103_12259.peridynamicIsotropicEnergy_micromodulus3D`.
- Fluid bond dissipation micropotential and three-dimensional micro-conductivity $K_{p,3d}$:
  - `Papers.arxiv_2103_12259.fluidBondDissipation`,
    `Papers.arxiv_2103_12259.fluidPairwiseFlow`,
    `Papers.arxiv_2103_12259.hasDerivAt_fluidBondDissipation`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation_eq_integral_ball_zero`.
  - `Papers.arxiv_2103_12259.onesVec3`,
    `Papers.arxiv_2103_12259.linearPressure3D`,
    `Papers.arxiv_2103_12259.exists_fluidBondDissipation_linearPressure3D_ne_radial`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation_affine`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation_linearPressure3D`.
  - `Papers.arxiv_2103_12259.classicalFluidDissipation`,
    `Papers.arxiv_2103_12259.hasFDerivAt_linearPressure3D`,
    `Papers.arxiv_2103_12259.classicalFluidDissipation_smul_onesVec3`.
  - `Papers.arxiv_2103_12259.microConductivity3D`,
    `Papers.arxiv_2103_12259.microConductivity3D_pos`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation_affine_eq_classical_iff`,
    `Papers.arxiv_2103_12259.peridynamicFluidDissipation_linearPressure3D_eq_classical_iff`,
    `Papers.arxiv_2103_12259.micromodulus3D_div_microConductivity3D`.

## Source correspondence

Corresponds to Section 2.3 ("Determination of stabilization parameters", lines 268–374) of
`arx_stability_ppm_final.tex` (`arXiv:2103.12259v1`):
- `\label{effective_force_density}`: `solidPairwiseForce`, `norm_solidPairwiseForce`.
- `\label{peridynamic_strain_energy_generic}`: `peridynamicStrainEnergy`.
- `\label{f_magnitude_from_potential}`: `hasDerivAt_solidBondPotential`, `deriv_solidBondPotential`.
- `\label{f_magnitude_specific_expression}`: `solidBondForceMag`, `solidBondForceMag_isotropic`.
- `\label{micro_potential_expression}`: `solidBondPotential`, `solidBondPotential_isotropic`.
- `\label{peridynamic_elastic_strain_energy}`: `peridynamicIsotropicEnergy`,
  `peridynamicIsotropicEnergy_eq`.
- `\label{classical_elastic_strain_energy}`: `classicalElasticEnergy`, `trace_isotropic_strain3D`,
  `applyMatrix_isotropicElasticity_smul_one`, `classicalElasticEnergy_smul_one`.
- `\label{peridynamic_micromodulus_3d}`: `micromodulus3D`,
  `peridynamicIsotropicEnergy_eq_classicalElasticEnergy_iff`,
  `peridynamicIsotropicEnergy_micromodulus3D`.
- `\label{peridynamic_pairwise_fluid_flow_density}`: `hasDerivAt_fluidBondDissipation`,
  `deriv_fluidBondDissipation`.
- `\label{peridynamic_fluid_potential_generic}`: `peridynamicFluidDissipation`.
- `\label{peridynamic_pairwise_fluid_flow}`: `fluidPairwiseFlow`.
- `\label{peridynamic_dissipation_micro_potential}`: `fluidBondDissipation`.
- `\label{linear_pressure_field_at_x_x'}`: `onesVec3`, `linearPressure3D`,
  `linearPressure3D_sub`.
- `\label{peridynamic_fluid_dissipation_energy}`: `peridynamicFluidDissipation_linearPressure3D`,
  `peridynamicFluidDissipation_affine`.
- `\label{classic_fluid_dissipation_energy_generic}`: `classicalFluidDissipation`,
  `classicalFluidDissipation_eq_inner`.
- `\label{classic_fluid_dissipation_energy}`: `classicalFluidDissipation_smul_onesVec3`.
- `\label{peridynamic_hydraulic_micro_conductivity_3d}`: `microConductivity3D`,
  `peridynamicFluidDissipation_linearPressure3D_eq_classical_iff`,
  `peridynamicFluidDissipation_affine_eq_classical_iff`.

## Formalization Notes

In `arXiv:2103.12259v1` (`arx_stability_ppm_final.tex`, line 351), substituting the linear pressure
field $p_w(x) = \mathscr{C}_2 (\mathbf{1} \cdot x)$ into
$w^f = \frac{1}{2} K_p \Phi^2 / |\xi|$ gives the directional bond expression
$w^f(\xi) = \frac{1}{2} K_p \mathscr{C}_2^2 (\mathbf{1} \cdot \xi)^2 / |\xi|$ rather than the
isotropic radial expression $\frac{1}{2} K_p \mathscr{C}_2^2 |\xi|$ pointwise on each bond (for
instance, $\mathbf{1} \cdot \xi = 0$ on the orthogonal bond
$\xi = (\delta/2, -\delta/2, 0)$, formalized in
`exists_fluidBondDissipation_linearPressure3D_ne_radial`). Integrating the exact directional
micropotential over the spherical horizon $B(x, \delta)$ annihilates the off-diagonal products
$\xi_i \xi_j$ ($i \ne j$) by coordinate-reflection symmetry and averages $(\mathbf{1} \cdot \xi)^2$
on each sphere of radius $|\xi|$ to $|\xi|^2$, recovering the exact integrated formula
$\mathscr{V} = \frac{\pi K_p \delta^4}{4} \mathscr{C}_2^2$ and the exact micro-conductivity
$K_{p,3d} = \frac{6 k_w}{\pi \delta^4}$.
-/

@[expose] public section

namespace Papers.arxiv_2103_12259

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Exact Three-Dimensional Euclidean Spherical Horizon Integrals -/

private lemma toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, MeasureTheory.measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal hpi]
  ring

private lemma setIntegral_ball_sub_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ x' in Metric.ball x δ, f (x' - x) =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, f ξ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have h : (fun x' ↦ (Metric.ball x δ).indicator (fun z ↦ f (z - x)) x') =
      fun x' ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ).indicator f (x' - x) := by
    ext x'
    simp [Set.indicator, Metric.mem_ball, dist_eq_norm]
  rw [h, integral_sub_right_eq_self]

private lemma setIntegral_ball_zero_comp_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, g (L ξ) =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, g ξ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have h : (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ).indicator (fun ξ ↦ g (L ξ)) =
      fun ξ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ).indicator g (L ξ) := by
    ext ξ
    simp [Set.indicator]
  rw [h]
  exact L.measurePreserving.integral_comp L.toMeasurableEquiv.measurableEmbedding _

private noncomputable def coordReflect3 (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ξ := WithLp.toLp 2 fun k ↦ if k = i then -ξ k else ξ k
  map_add' ξ ζ := by
    ext k
    dsimp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c ξ := by
    ext k
    dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun ξ := WithLp.toLp 2 fun k ↦ if k = i then -ξ k else ξ k
  left_inv ξ := by
    ext k
    dsimp only
    split_ifs <;> simp
  right_inv ξ := by
    ext k
    dsimp only
    split_ifs <;> simp
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖(if k = i then -ξ k else ξ k)‖ ^ 2 = ‖ξ k‖ ^ 2
    split_ifs <;> simp

private lemma coordReflect3_apply (i k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    coordReflect3 i ξ k = if k = i then -ξ k else ξ k := rfl

private lemma integrableOn_ball_norm (δ : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖ξ‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ) volume :=
  (continuous_norm.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 δ)).mono_set Metric.ball_subset_closedBall

private lemma integrableOn_ball_coord_mul_div_norm (δ : ℝ) (i j : Fin 3) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ i * ξ j / ‖ξ‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ) volume := by
  refine (integrableOn_ball_norm δ).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (((PiLp.continuous_apply 2 _ i).measurable.mul
      (PiLp.continuous_apply 2 _ j).measurable).div
        continuous_norm.measurable).aestronglyMeasurable
  · rcases eq_or_ne ‖ξ‖ 0 with h0 | h0
    · simp [h0]
    · have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h0)
      have hi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
      have hj : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
      exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

/-- The integral of the Euclidean norm `‖ξ‖` over the open ball `B(0, δ) ⊂ ℝ³` equals `π δ⁴`
for `δ ≥ 0`. -/
theorem integral_ball_fin_three_norm {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ‖ξ‖ = Real.pi * δ ^ 4 := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo (integrableOn_ball_norm δ)]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      (fun s : ℝ ↦ (4 * Real.pi) * s ^ 3)
      (Set.Ioo 0 δ) := fun s hs ↦ by
    have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ = s := fun θ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
    simp_rw [hnorm]
    rw [integral_const, smul_eq_mul, smul_eq_mul, toSphere_real_univ_fin_three]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ, integral_pow]
  ring

/-- Translation-invariant form of `integral_ball_fin_three_norm`: integrating `‖x' - x‖` over the
shifted horizon `B(x, δ) ⊂ ℝ³` yields `π δ⁴` for `δ ≥ 0`. -/
theorem integral_ball_fin_three_norm_sub (x : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x' in Metric.ball x δ, ‖x' - x‖ = Real.pi * δ ^ 4 := by
  rw [setIntegral_ball_sub_eq_zero x δ (fun ξ ↦ ‖ξ‖), integral_ball_fin_three_norm hδ]

/-- Second-moment radial horizon integral on `B(0, δ) ⊂ ℝ³`:
`∫_{B(0, δ)} (ξ_i ξ_j / ‖ξ‖) dV = (π δ⁴ / 3) δ_{ij}` for `δ ≥ 0`. -/
theorem integral_ball_fin_three_coord_mul_div_norm {δ : ℝ} (hδ : 0 ≤ δ) (i j : Fin 3) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ξ i * ξ j / ‖ξ‖ =
      if i = j then Real.pi * δ ^ 4 / 3 else 0 := by
  split_ifs with hij
  · subst hij
    let I : Fin 3 → ℝ := fun k ↦
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ξ k * ξ k / ‖ξ‖
    have hswap : ∀ k : Fin 3, I k = I i := fun k ↦ by
      let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
      have hL := setIntegral_ball_zero_comp_linearIsometryEquiv L δ
        (fun ξ ↦ ξ i * ξ i / ‖ξ‖)
      have hfun : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ L ξ i * L ξ i / ‖L ξ‖) =
          fun ξ ↦ ξ k * ξ k / ‖ξ‖ := by
        ext ξ
        simp [L, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [hfun] at hL
      exact hL
    have hsum : ∑ k : Fin 3, I k = Real.pi * δ ^ 4 := by
      dsimp only [I]
      rw [← integral_finsetSum _ (fun k _ ↦ integrableOn_ball_coord_mul_div_norm δ k k)]
      have hpt : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ∑ k : Fin 3, ξ k * ξ k / ‖ξ‖) =
          fun ξ ↦ ‖ξ‖ := by
        ext ξ
        rw [← Finset.sum_div]
        have hsq : ∑ k : Fin 3, ξ k * ξ k = ‖ξ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
        rw [hsq]
        rcases eq_or_ne ‖ξ‖ 0 with h0 | h0
        · simp [h0]
        · field_simp [h0]
      rw [hpt, integral_ball_fin_three_norm hδ]
    have h3 : ∑ k : Fin 3, I k = 3 * I i := by
      rw [Fin.sum_univ_three, hswap 0, hswap 1, hswap 2]
      ring
    linarith
  · have hL := setIntegral_ball_zero_comp_linearIsometryEquiv (coordReflect3 i) δ
      (fun ξ ↦ ξ i * ξ j / ‖ξ‖)
    have hneg : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        coordReflect3 i ξ i * coordReflect3 i ξ j / ‖coordReflect3 i ξ‖) =
        fun ξ ↦ -(ξ i * ξ j / ‖ξ‖) := by
      ext ξ
      simp only [LinearIsometryEquiv.norm_map, coordReflect3_apply, ↓reduceIte, Ne.symm hij]
      ring
    rw [hneg, integral_neg] at hL
    linarith

/-- For any vector `g ∈ ℝ³` and horizon radius `δ ≥ 0`, integrating `⟪g, ξ⟫² / ‖ξ‖` over
`B(0, δ)` yields `(π δ⁴ / 3) ‖g‖²`. -/
theorem integral_ball_fin_three_inner_sq_div_norm {δ : ℝ} (hδ : 0 ≤ δ)
    (g : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, (inner ℝ g ξ) ^ 2 / ‖ξ‖ =
      (Real.pi * δ ^ 4 / 3) * ‖g‖ ^ 2 := by
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (inner ℝ g ξ) ^ 2 / ‖ξ‖) =
      fun ξ ↦ ∑ i : Fin 3, ∑ j : Fin 3, (g i * g j) * (ξ i * ξ j / ‖ξ‖) := by
    ext ξ
    have hinner : inner ℝ g ξ = ∑ i : Fin 3, g i * ξ i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hinner, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrableOn_ball_coord_mul_div_norm δ i j).const_mul (g i * g j)]
  have hrow : ∀ i : Fin 3,
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        ∑ j : Fin 3, (g i * g j) * (ξ i * ξ j / ‖ξ‖)) =
        (Real.pi * δ ^ 4 / 3) * (g i) ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦
        (integrableOn_ball_coord_mul_div_norm δ i j).const_mul (g i * g j)]
    have hterm : ∀ j : Fin 3,
        (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
          (g i * g j) * (ξ i * ξ j / ‖ξ‖)) =
          if i = j then (Real.pi * δ ^ 4 / 3) * (g i) ^ 2 else 0 := fun j ↦ by
      rw [integral_const_mul, integral_ball_fin_three_coord_mul_div_norm hδ i j]
      split_ifs with hij
      · subst hij
        ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-! ### Solid Microelastic Bond Model and Three-Dimensional Micromodulus -/

/-- Microelastic bond strain-energy micropotential `w_s(C, η, ξ) = C η² / (2 ξ)` for micromodulus
`C`, relative displacement magnitude `η`, and reference bond length `ξ`. -/
noncomputable def solidBondPotential (C η ξ : ℝ) : ℝ :=
  C * η ^ 2 / (2 * ξ)

/-- Unfolding equation for `solidBondPotential`. -/
theorem solidBondPotential_def (C η ξ : ℝ) :
    solidBondPotential C η ξ = C * η ^ 2 / (2 * ξ) := rfl

@[simp, grind =]
theorem solidBondPotential_zero_stretch (C ξ : ℝ) : solidBondPotential C 0 ξ = 0 := by
  simp [solidBondPotential_def]

@[simp, grind =]
theorem solidBondPotential_zero_modulus (η ξ : ℝ) : solidBondPotential 0 η ξ = 0 := by
  simp [solidBondPotential_def]

@[simp, grind =]
theorem solidBondPotential_zero_bond (C η : ℝ) : solidBondPotential C η 0 = 0 := by
  simp [solidBondPotential_def]

@[simp, grind =]
theorem solidBondPotential_neg_stretch (C η ξ : ℝ) :
    solidBondPotential C (-η) ξ = solidBondPotential C η ξ := by
  simp [solidBondPotential_def]

/-- For nonnegative micromodulus `C ≥ 0` and bond length `ξ ≥ 0`, the solid bond micropotential is
nonnegative. -/
theorem solidBondPotential_nonneg {C ξ : ℝ} (hC : 0 ≤ C) (hξ : 0 ≤ ξ) (η : ℝ) :
    0 ≤ solidBondPotential C η ξ := by
  rw [solidBondPotential_def]
  positivity

/-- For positive micromodulus `C > 0`, nonzero stretch `η ≠ 0`, and positive bond length `ξ > 0`,
the solid bond micropotential is strictly positive. -/
theorem solidBondPotential_pos {C η ξ : ℝ} (hC : 0 < C) (hη : η ≠ 0) (hξ : 0 < ξ) :
    0 < solidBondPotential C η ξ := by
  rw [solidBondPotential_def]
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  positivity

/-- Scalar magnitude `f(C, η, ξ) = C η / ξ` of the pairwise microelastic bond force density. -/
noncomputable def solidBondForceMag (C η ξ : ℝ) : ℝ :=
  C * η / ξ

/-- Unfolding equation for `solidBondForceMag`. -/
theorem solidBondForceMag_def (C η ξ : ℝ) :
    solidBondForceMag C η ξ = C * η / ξ := rfl

@[simp, grind =]
theorem solidBondForceMag_zero_stretch (C ξ : ℝ) : solidBondForceMag C 0 ξ = 0 := by
  simp [solidBondForceMag_def]

@[simp, grind =]
theorem solidBondForceMag_zero_modulus (η ξ : ℝ) : solidBondForceMag 0 η ξ = 0 := by
  simp [solidBondForceMag_def]

@[simp, grind =]
theorem solidBondForceMag_zero_bond (C η : ℝ) : solidBondForceMag C η 0 = 0 := by
  simp [solidBondForceMag_def]

@[simp, grind =]
theorem solidBondForceMag_neg_stretch (C η ξ : ℝ) :
    solidBondForceMag C (-η) ξ = -solidBondForceMag C η ξ := by
  rw [solidBondForceMag_def, solidBondForceMag_def]
  ring

/-- Under uniform extension `η = C₁ ξ` on a nonzero bond `ξ ≠ 0`, the bond force magnitude reduces
to `C C₁`. -/
theorem solidBondForceMag_isotropic {C C₁ ξ : ℝ} (hξ : ξ ≠ 0) :
    solidBondForceMag C (C₁ * ξ) ξ = C * C₁ := by
  rw [solidBondForceMag_def]
  field_simp [hξ]

/-- Partial derivative relation `∂w_s/∂η = f(C, η, ξ)` deriving the pairwise bond force magnitude
from the microelastic bond potential. -/
theorem hasDerivAt_solidBondPotential (C η ξ : ℝ) :
    HasDerivAt (fun s ↦ solidBondPotential C s ξ) (solidBondForceMag C η ξ) η := by
  have hfun : (fun s : ℝ ↦ solidBondPotential C s ξ) = fun s ↦ (C / (2 * ξ)) * s ^ 2 := by
    ext s
    rw [solidBondPotential_def]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (C / (2 * ξ)) * s ^ 2)
      ((C / (2 * ξ)) * ((2 : ℕ) * η ^ (2 - 1))) η :=
    (hasDerivAt_pow 2 η).const_mul (C / (2 * ξ))
  refine hd.congr_deriv ?_
  rw [solidBondForceMag_def]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · field_simp [hξ]
    ring

@[simp]
theorem deriv_solidBondPotential (C η ξ : ℝ) :
    deriv (fun s ↦ solidBondPotential C s ξ) η = solidBondForceMag C η ξ :=
  (hasDerivAt_solidBondPotential C η ξ).deriv

/-- Effective pairwise microelastic force density vector
`f(η, ξ) = (f(C, ‖η‖, ‖ξ‖) / ‖ξ + η‖) • (ξ + η)` directed along the deformed bond `ξ + η`. -/
noncomputable def solidPairwiseForce (C : ℝ) (ηVec ξVec : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (solidBondForceMag C ‖ηVec‖ ‖ξVec‖ / ‖ξVec + ηVec‖) • (ξVec + ηVec)

/-- Unfolding equation for `solidPairwiseForce`. -/
theorem solidPairwiseForce_def (C : ℝ) (ηVec ξVec : EuclideanSpace ℝ (Fin 3)) :
    solidPairwiseForce C ηVec ξVec =
      (solidBondForceMag C ‖ηVec‖ ‖ξVec‖ / ‖ξVec + ηVec‖) • (ξVec + ηVec) := rfl

@[simp, grind =]
theorem solidPairwiseForce_apply (C : ℝ) (ηVec ξVec : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    solidPairwiseForce C ηVec ξVec i =
      (solidBondForceMag C ‖ηVec‖ ‖ξVec‖ / ‖ξVec + ηVec‖) * (ξVec i + ηVec i) := by
  simp [solidPairwiseForce_def]
  ring

@[simp, grind =]
theorem solidPairwiseForce_zero_stretch (C : ℝ) (ξVec : EuclideanSpace ℝ (Fin 3)) :
    solidPairwiseForce C 0 ξVec = 0 := by
  simp [solidPairwiseForce_def]

@[simp, grind =]
theorem solidPairwiseForce_zero_modulus (ηVec ξVec : EuclideanSpace ℝ (Fin 3)) :
    solidPairwiseForce 0 ηVec ξVec = 0 := by
  simp [solidPairwiseForce_def]

@[simp, grind =]
theorem solidPairwiseForce_zero_bond (C : ℝ) (ηVec : EuclideanSpace ℝ (Fin 3)) :
    solidPairwiseForce C ηVec 0 = 0 := by
  simp [solidPairwiseForce_def]

/-- When the deformed bond vector `ξVec + ηVec` is nonzero, the Euclidean norm of
`solidPairwiseForce` equals `|solidBondForceMag C ‖ηVec‖ ‖ξVec‖|`. -/
theorem norm_solidPairwiseForce {C : ℝ} {ηVec ξVec : EuclideanSpace ℝ (Fin 3)}
    (hdef : ξVec + ηVec ≠ 0) :
    ‖solidPairwiseForce C ηVec ξVec‖ = |solidBondForceMag C ‖ηVec‖ ‖ξVec‖| := by
  have hpos : 0 < ‖ξVec + ηVec‖ := norm_pos_iff.mpr hdef
  rw [solidPairwiseForce_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
    div_mul_cancel₀ _ hpos.ne']

/-- Orthogonal frame-indifference (`O(3)`-equivariance) of `solidPairwiseForce`. -/
theorem map_solidPairwiseForce (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (C : ℝ) (ηVec ξVec : EuclideanSpace ℝ (Fin 3)) :
    L (solidPairwiseForce C ηVec ξVec) = solidPairwiseForce C (L ηVec) (L ξVec) := by
  rw [solidPairwiseForce_def, solidPairwiseForce_def, map_smul, map_add, ← map_add L,
    L.norm_map, L.norm_map, L.norm_map]

/-- Generic peridynamic solid strain energy density `(1 / 2) ∫_{B(0, δ)} w(ξ) dV` owning half the
micropotential of each bond in the spherical horizon `B(0, δ) ⊂ ℝ³`. -/
noncomputable def peridynamicStrainEnergy (w : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ) : ℝ :=
  (1 / 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, w ξ

/-- Unfolding equation for `peridynamicStrainEnergy`. -/
theorem peridynamicStrainEnergy_def (w : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ) :
    peridynamicStrainEnergy w δ =
      (1 / 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, w ξ := rfl

@[simp, grind =]
theorem peridynamicStrainEnergy_zero (δ : ℝ) :
    peridynamicStrainEnergy (fun _ ↦ 0) δ = 0 := by
  simp [peridynamicStrainEnergy_def]

/-- For a nonpositive horizon radius `δ ≤ 0`, `peridynamicStrainEnergy w δ` vanishes. -/
theorem peridynamicStrainEnergy_of_nonpos (w : EuclideanSpace ℝ (Fin 3) → ℝ) {δ : ℝ}
    (hδ : δ ≤ 0) : peridynamicStrainEnergy w δ = 0 := by
  rw [peridynamicStrainEnergy_def, Metric.ball_eq_empty.mpr hδ, setIntegral_empty, mul_zero]

/-- Homogeneity of `peridynamicStrainEnergy` under scalar multiplication of the micropotential. -/
theorem peridynamicStrainEnergy_const_mul (c : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ) :
    peridynamicStrainEnergy (fun ξ ↦ c * w ξ) δ = c * peridynamicStrainEnergy w δ := by
  rw [peridynamicStrainEnergy_def, peridynamicStrainEnergy_def, integral_const_mul]
  ring

/-- Under isotropic relative displacement `ηVec = C₁ • ξ`, the solid bond micropotential evaluates
to `(1 / 2) C C₁² ‖ξ‖` on every bond `ξ ∈ ℝ³`. -/
theorem solidBondPotential_isotropic (C C₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    solidBondPotential C ‖C₁ • ξ‖ ‖ξ‖ = (1 / 2) * C * C₁ ^ 2 * ‖ξ‖ := by
  rw [solidBondPotential_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rcases eq_or_ne ‖ξ‖ 0 with h0 | h0
  · simp [h0]
  · field_simp [h0]

/-- Peridynamic elastic strain energy density `(1 / 2) ∫_{B(0, δ)} w_s(C, ‖C₁ • ξ‖, ‖ξ‖) dV` of a
three-dimensional solid skeleton under isotropic extension `ηVec(ξ) = C₁ • ξ`. -/
noncomputable def peridynamicIsotropicEnergy (C C₁ δ : ℝ) : ℝ :=
  (1 / 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
    solidBondPotential C ‖C₁ • ξ‖ ‖ξ‖

/-- Unfolding equation for `peridynamicIsotropicEnergy`. -/
theorem peridynamicIsotropicEnergy_def (C C₁ δ : ℝ) :
    peridynamicIsotropicEnergy C C₁ δ =
      (1 / 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        solidBondPotential C ‖C₁ • ξ‖ ‖ξ‖ := rfl

/-- Identification of `peridynamicIsotropicEnergy` as an instance of `peridynamicStrainEnergy`. -/
theorem peridynamicIsotropicEnergy_eq_peridynamicStrainEnergy (C C₁ δ : ℝ) :
    peridynamicIsotropicEnergy C C₁ δ =
      peridynamicStrainEnergy (fun ξ ↦ solidBondPotential C ‖C₁ • ξ‖ ‖ξ‖) δ := rfl

@[simp, grind =]
theorem peridynamicIsotropicEnergy_zero_modulus (C₁ δ : ℝ) :
    peridynamicIsotropicEnergy 0 C₁ δ = 0 := by
  simp [peridynamicIsotropicEnergy_def]

@[simp, grind =]
theorem peridynamicIsotropicEnergy_zero_strain (C δ : ℝ) :
    peridynamicIsotropicEnergy C 0 δ = 0 := by
  simp [peridynamicIsotropicEnergy_def]

@[simp, grind =]
theorem peridynamicIsotropicEnergy_neg_strain (C C₁ δ : ℝ) :
    peridynamicIsotropicEnergy C (-C₁) δ = peridynamicIsotropicEnergy C C₁ δ := by
  simp [peridynamicIsotropicEnergy_def, norm_smul]

/-- Closed-form spherical evaluation of the three-dimensional peridynamic isotropic strain energy:
for `δ ≥ 0`, `peridynamicIsotropicEnergy C C₁ δ = (π C δ⁴ / 4) C₁²`. -/
theorem peridynamicIsotropicEnergy_eq {C C₁ δ : ℝ} (hδ : 0 ≤ δ) :
    peridynamicIsotropicEnergy C C₁ δ = (Real.pi * C * δ ^ 4 / 4) * C₁ ^ 2 := by
  rw [peridynamicIsotropicEnergy_def]
  simp_rw [solidBondPotential_isotropic]
  rw [integral_const_mul, integral_ball_fin_three_norm hδ]
  ring

/-- Classical three-dimensional isotropic linear elastic strain energy density
`(1 / 2) ⟪L(K^e, μ^e) : ε, ε⟫_F` on `3 × 3` strain matrices `ε`. -/
noncomputable def classicalElasticEnergy (Ke μe : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * ⟪Elasticity.applyMatrix (Elasticity.isotropicElasticity Ke μe) ε, ε⟫_ℝ

/-- Unfolding equation for `classicalElasticEnergy`. -/
theorem classicalElasticEnergy_def (Ke μe : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    classicalElasticEnergy Ke μe ε =
      (1 / 2) * ⟪Elasticity.applyMatrix (Elasticity.isotropicElasticity Ke μe) ε, ε⟫_ℝ := rfl

@[simp, grind =]
theorem classicalElasticEnergy_zero (Ke μe : ℝ) :
    classicalElasticEnergy Ke μe 0 = 0 := by
  simp [classicalElasticEnergy_def]

/-- Spherical–deviatoric decomposition of classical three-dimensional isotropic elastic strain
energy for any symmetric strain tensor `ε`:
`(1 / 2) K^e (tr ε)² + μ^e ‖dev ε‖_F²`. -/
theorem classicalElasticEnergy_of_isSymm (Ke μe : ℝ) {ε : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : ε.IsSymm) :
    classicalElasticEnergy Ke μe ε =
      (1 / 2) * Ke * ε.trace ^ 2 + μe * ‖Elasticity.deviatoric ε‖ ^ 2 := by
  have h1 : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), ε⟫_ℝ = ε.trace := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [classicalElasticEnergy_def, Elasticity.isotropicElasticity_def,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hε]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [inner_add_left, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, h1, Elasticity.frobenius_inner_deviatoric_left,
    real_inner_self_eq_norm_sq]
  ring

/-- Nonnegativity of `classicalElasticEnergy` on symmetric strain tensors for `K^e ≥ 0` and
`μ^e ≥ 0`. -/
theorem classicalElasticEnergy_nonneg_of_isSymm {Ke μe : ℝ} (hKe : 0 ≤ Ke) (hμe : 0 ≤ μe)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    0 ≤ classicalElasticEnergy Ke μe ε := by
  rw [classicalElasticEnergy_of_isSymm Ke μe hε]
  positivity

/-- Volumetric strain `tr(C₁ • 1) = 3 C₁` of a three-dimensional isotropic strain tensor. -/
theorem trace_isotropic_strain3D (C₁ : ℝ) :
    (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * C₁ := by
  simp [mul_comm]

/-- Effective stress `L(K^e, μ^e) : (C₁ • 1) = (3 K^e C₁) • 1` under three-dimensional isotropic
strain, independent of the shear modulus `μ^e`. -/
theorem applyMatrix_isotropicElasticity_smul_one (Ke μe C₁ : ℝ) :
    Elasticity.applyMatrix (Elasticity.isotropicElasticity Ke μe)
      (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (3 * Ke * C₁) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hsymm : (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := Matrix.isSymm_one.smul C₁
  rw [Elasticity.isotropicElasticity_def,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hsymm,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, smul_zero, add_zero,
    trace_isotropic_strain3D]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  congr 1
  ring

/-- Under three-dimensional isotropic strain `ε = C₁ • 1`, the classical elastic strain energy
density equals `(9 K^e / 2) C₁²`, independent of the shear modulus `μ^e`. -/
@[simp, grind =]
theorem classicalElasticEnergy_smul_one (Ke μe C₁ : ℝ) :
    classicalElasticEnergy Ke μe (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (9 * Ke / 2) * C₁ ^ 2 := by
  have hsymm : (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := Matrix.isSymm_one.smul C₁
  rw [classicalElasticEnergy_of_isSymm Ke μe hsymm, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_one, smul_zero, norm_zero, trace_isotropic_strain3D]
  ring

/-- Three-dimensional peridynamic solid micromodulus `C_{3d} = 18 K^e / (π δ⁴)` determined by
spherical strain-energy equivalence with classical isotropic elasticity. -/
noncomputable def micromodulus3D (Ke δ : ℝ) : ℝ :=
  18 * Ke / (Real.pi * δ ^ 4)

/-- Unfolding equation for `micromodulus3D`. -/
theorem micromodulus3D_def (Ke δ : ℝ) :
    micromodulus3D Ke δ = 18 * Ke / (Real.pi * δ ^ 4) := rfl

@[simp, grind =]
theorem micromodulus3D_zero_modulus (δ : ℝ) : micromodulus3D 0 δ = 0 := by
  simp [micromodulus3D_def]

@[simp, grind =]
theorem micromodulus3D_zero_horizon (Ke : ℝ) : micromodulus3D Ke 0 = 0 := by
  simp [micromodulus3D_def]

/-- For positive bulk modulus `K^e > 0` and horizon radius `δ > 0`, `micromodulus3D Ke δ > 0`. -/
theorem micromodulus3D_pos {Ke δ : ℝ} (hKe : 0 < Ke) (hδ : 0 < δ) :
    0 < micromodulus3D Ke δ := by
  rw [micromodulus3D_def]
  positivity

/-- Scaling the horizon radius by `c` scales `micromodulus3D` by `c⁻⁴`. -/
theorem micromodulus3D_scale_horizon (Ke c δ : ℝ) :
    micromodulus3D Ke (c * δ) = micromodulus3D Ke δ / c ^ 4 := by
  rw [micromodulus3D_def, micromodulus3D_def, mul_pow, div_div]
  ring_nf

/-- Unconditional three-dimensional solid strain-energy equivalence: for `δ > 0` and all `C₁ ∈ ℝ`,
the peridynamic isotropic strain energy with `C = micromodulus3D Ke δ` equals the classical elastic
strain energy of `C₁ • 1`. -/
theorem peridynamicIsotropicEnergy_micromodulus3D {Ke μe C₁ δ : ℝ} (hδ : 0 < δ) :
    peridynamicIsotropicEnergy (micromodulus3D Ke δ) C₁ δ =
      classicalElasticEnergy Ke μe (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [peridynamicIsotropicEnergy_eq hδ.le, classicalElasticEnergy_smul_one, micromodulus3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4]
  ring

/-- Characterization of `micromodulus3D`: for `δ > 0` and any nonzero isotropic extension `C₁ ≠ 0`,
peridynamic and classical isotropic elastic strain energies agree if and only if
`C = micromodulus3D Ke δ`. -/
theorem peridynamicIsotropicEnergy_eq_classicalElasticEnergy_iff {C Ke μe C₁ δ : ℝ}
    (hδ : 0 < δ) (hC₁ : C₁ ≠ 0) :
    peridynamicIsotropicEnergy C C₁ δ =
      classicalElasticEnergy Ke μe (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔
      C = micromodulus3D Ke δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ peridynamicIsotropicEnergy_micromodulus3D hδ⟩
  rw [peridynamicIsotropicEnergy_eq hδ.le, classicalElasticEnergy_smul_one] at h
  have hC₁2 : C₁ ^ 2 ≠ 0 := pow_ne_zero 2 hC₁
  have hcoef : Real.pi * C * δ ^ 4 / 4 = 9 * Ke / 2 := mul_right_cancel₀ hC₁2 h
  rw [micromodulus3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4] at hcoef ⊢
  linarith

/-! ### Fluid Dissipation Micropotential, Spherical Averaging, and Micro-Conductivity -/

/-- Bond-level pore-fluid dissipation micropotential `w^f(K_p, Φ, ξ) = (1 / 2) K_p Φ² / ξ` for
micro-conductivity `K_p`, bond pressure difference `Φ = p'_w - p_w`, and bond length `ξ`. -/
noncomputable def fluidBondDissipation (Kp Φ ξ : ℝ) : ℝ :=
  (1 / 2) * Kp * Φ ^ 2 / ξ

/-- Unfolding equation for `fluidBondDissipation`. -/
theorem fluidBondDissipation_def (Kp Φ ξ : ℝ) :
    fluidBondDissipation Kp Φ ξ = (1 / 2) * Kp * Φ ^ 2 / ξ := rfl

/-- Structural identity between `fluidBondDissipation` and `solidBondPotential` under the mapping
`(K_p, Φ, ξ) ↦ (C, η, ξ)`. -/
theorem fluidBondDissipation_eq_solidBondPotential (Kp Φ ξ : ℝ) :
    fluidBondDissipation Kp Φ ξ = solidBondPotential Kp Φ ξ := by
  rw [fluidBondDissipation_def, solidBondPotential_def]
  ring

@[simp, grind =]
theorem fluidBondDissipation_zero_diff (Kp ξ : ℝ) : fluidBondDissipation Kp 0 ξ = 0 := by
  simp [fluidBondDissipation_def]

@[simp, grind =]
theorem fluidBondDissipation_zero_cond (Φ ξ : ℝ) : fluidBondDissipation 0 Φ ξ = 0 := by
  simp [fluidBondDissipation_def]

@[simp, grind =]
theorem fluidBondDissipation_zero_bond (Kp Φ : ℝ) : fluidBondDissipation Kp Φ 0 = 0 := by
  simp [fluidBondDissipation_def]

@[simp, grind =]
theorem fluidBondDissipation_neg_diff (Kp Φ ξ : ℝ) :
    fluidBondDissipation Kp (-Φ) ξ = fluidBondDissipation Kp Φ ξ := by
  simp [fluidBondDissipation_def]

/-- Nonnegativity of `fluidBondDissipation` for `K_p ≥ 0` and `ξ ≥ 0`. -/
theorem fluidBondDissipation_nonneg {Kp ξ : ℝ} (hKp : 0 ≤ Kp) (hξ : 0 ≤ ξ) (Φ : ℝ) :
    0 ≤ fluidBondDissipation Kp Φ ξ := by
  rw [fluidBondDissipation_def]
  positivity

/-- Pairwise bond fluid flow density `f_w(K_p, Φ, ξ) = K_p Φ / ξ`. -/
noncomputable def fluidPairwiseFlow (Kp Φ ξ : ℝ) : ℝ :=
  Kp * Φ / ξ

/-- Unfolding equation for `fluidPairwiseFlow`. -/
theorem fluidPairwiseFlow_def (Kp Φ ξ : ℝ) :
    fluidPairwiseFlow Kp Φ ξ = Kp * Φ / ξ := rfl

@[simp, grind =]
theorem fluidPairwiseFlow_zero_diff (Kp ξ : ℝ) : fluidPairwiseFlow Kp 0 ξ = 0 := by
  simp [fluidPairwiseFlow_def]

@[simp, grind =]
theorem fluidPairwiseFlow_zero_cond (Φ ξ : ℝ) : fluidPairwiseFlow 0 Φ ξ = 0 := by
  simp [fluidPairwiseFlow_def]

@[simp, grind =]
theorem fluidPairwiseFlow_zero_bond (Kp Φ : ℝ) : fluidPairwiseFlow Kp Φ 0 = 0 := by
  simp [fluidPairwiseFlow_def]

@[simp, grind =]
theorem fluidPairwiseFlow_neg_diff (Kp Φ ξ : ℝ) :
    fluidPairwiseFlow Kp (-Φ) ξ = -fluidPairwiseFlow Kp Φ ξ := by
  rw [fluidPairwiseFlow_def, fluidPairwiseFlow_def]
  ring

/-- Partial derivative relation `∂w^f/∂Φ = f_w(K_p, Φ, ξ)` deriving the pairwise bond fluid flow
density from the fluid dissipation micropotential. -/
theorem hasDerivAt_fluidBondDissipation (Kp Φ ξ : ℝ) :
    HasDerivAt (fun s ↦ fluidBondDissipation Kp s ξ) (fluidPairwiseFlow Kp Φ ξ) Φ := by
  simp_rw [fluidBondDissipation_eq_solidBondPotential]
  exact hasDerivAt_solidBondPotential Kp Φ ξ

@[simp]
theorem deriv_fluidBondDissipation (Kp Φ ξ : ℝ) :
    deriv (fun s ↦ fluidBondDissipation Kp s ξ) Φ = fluidPairwiseFlow Kp Φ ξ :=
  (hasDerivAt_fluidBondDissipation Kp Φ ξ).deriv

/-- Total peridynamic pore-fluid dissipation potential
`(1 / 2) ∫_{B(x, δ)} w^f(K_p, p_w(x') - p_w(x), ‖x' - x‖) dV'` at material point `x ∈ ℝ³` over
its spherical horizon `B(x, δ)`. -/
noncomputable def peridynamicFluidDissipation (Kp : ℝ)
    (pw : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) : ℝ :=
  (1 / 2) * ∫ x' in Metric.ball x δ, fluidBondDissipation Kp (pw x' - pw x) ‖x' - x‖

/-- Unfolding equation for `peridynamicFluidDissipation`. -/
theorem peridynamicFluidDissipation_def (Kp : ℝ)
    (pw : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    peridynamicFluidDissipation Kp pw x δ =
      (1 / 2) * ∫ x' in Metric.ball x δ, fluidBondDissipation Kp (pw x' - pw x) ‖x' - x‖ := rfl

/-- Translation change of variables rewriting `peridynamicFluidDissipation` at `x` as an integral
over the centered spherical horizon `B(0, δ)`. -/
theorem peridynamicFluidDissipation_eq_integral_ball_zero (Kp : ℝ)
    (pw : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    peridynamicFluidDissipation Kp pw x δ =
      (1 / 2) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        fluidBondDissipation Kp (pw (x + ξ) - pw x) ‖ξ‖ := by
  rw [peridynamicFluidDissipation_def]
  congr 1
  have h := setIntegral_ball_sub_eq_zero x δ
    (fun ξ ↦ fluidBondDissipation Kp (pw (x + ξ) - pw x) ‖ξ‖)
  simpa only [add_sub_cancel] using h

@[simp, grind =]
theorem peridynamicFluidDissipation_zero_cond (pw : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    peridynamicFluidDissipation 0 pw x δ = 0 := by
  simp [peridynamicFluidDissipation_def]

@[simp]
theorem peridynamicFluidDissipation_const (Kp c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    peridynamicFluidDissipation Kp (fun _ ↦ c) x δ = 0 := by
  simp [peridynamicFluidDissipation_def]

/-- Adding a spatially constant datum pressure `p₀` leaves `peridynamicFluidDissipation`
unchanged. -/
theorem peridynamicFluidDissipation_add_const (Kp p₀ : ℝ)
    (pw : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    peridynamicFluidDissipation Kp (fun z ↦ p₀ + pw z) x δ =
      peridynamicFluidDissipation Kp pw x δ := by
  simp only [peridynamicFluidDissipation_def, add_sub_add_left_eq_sub]

/-- The all-ones vector `(1, 1, 1) ∈ ℝ³`. -/
noncomputable def onesVec3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Unfolding equation for `onesVec3`. -/
theorem onesVec3_def : onesVec3 = WithLp.toLp 2 fun _ ↦ 1 := rfl

@[simp, grind =]
theorem onesVec3_apply (i : Fin 3) : onesVec3 i = 1 := rfl

/-- Squared Euclidean norm `‖(1, 1, 1)‖² = 3`. -/
@[simp, grind =]
theorem norm_sq_onesVec3 : ‖onesVec3‖ ^ 2 = 3 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  norm_num

/-- Nonvanishing of `onesVec3`. -/
theorem onesVec3_ne_zero : onesVec3 ≠ 0 := by
  intro h
  have hsq := norm_sq_onesVec3
  rw [h, norm_zero] at hsq
  norm_num at hsq

/-- Inner product `⟪(1, 1, 1), x⟫ = x_0 + x_1 + x_2` on `ℝ³`. -/
theorem inner_onesVec3 (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ onesVec3 x = x 0 + x 1 + x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [onesVec3_apply, RCLike.inner_apply, conj_trivial, mul_one]

/-- Three-dimensional linear pore-water pressure field `p_w(x) = C₂ ⟪(1, 1, 1), x⟫`. -/
noncomputable def linearPressure3D (C₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  C₂ * inner ℝ onesVec3 x

/-- Unfolding equation for `linearPressure3D`. -/
theorem linearPressure3D_def (C₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    linearPressure3D C₂ x = C₂ * inner ℝ onesVec3 x := rfl

@[simp, grind =]
theorem linearPressure3D_zero_coeff (x : EuclideanSpace ℝ (Fin 3)) :
    linearPressure3D 0 x = 0 := by
  simp [linearPressure3D_def]

@[simp, grind =]
theorem linearPressure3D_zero_point (C₂ : ℝ) :
    linearPressure3D C₂ 0 = 0 := by
  simp [linearPressure3D_def]

/-- Inner-product representation `linearPressure3D C₂ x = ⟪C₂ • (1, 1, 1), x⟫`. -/
theorem linearPressure3D_eq_inner_smul (C₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    linearPressure3D C₂ x = inner ℝ (C₂ • onesVec3) x := by
  rw [linearPressure3D_def, real_inner_smul_left]

/-- Pressure difference `p_w(x') - p_w(x) = C₂ ⟪(1, 1, 1), x' - x⟫` across a bond `x' - x`. -/
theorem linearPressure3D_sub (C₂ : ℝ) (x' x : EuclideanSpace ℝ (Fin 3)) :
    linearPressure3D C₂ x' - linearPressure3D C₂ x = C₂ * inner ℝ onesVec3 (x' - x) := by
  rw [linearPressure3D_def, linearPressure3D_def, inner_sub_right]
  ring

/-- Shifted bond pressure difference `p_w(x + ξ) - p_w(x) = C₂ ⟪(1, 1, 1), ξ⟫`. -/
theorem linearPressure3D_add_sub (C₂ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 3)) :
    linearPressure3D C₂ (x + ξ) - linearPressure3D C₂ x = C₂ * inner ℝ onesVec3 ξ := by
  rw [linearPressure3D_sub, add_sub_cancel_left]

/-- Exact directional bond dissipation formula under `linearPressure3D`: on any bond `ξ`,
`w^f = (1 / 2) K_p C₂² ⟪(1, 1, 1), ξ⟫² / ‖ξ‖`, which depends on the angle between `ξ` and
`(1, 1, 1)` rather than solely on `‖ξ‖`. -/
theorem fluidBondDissipation_linearPressure3D (Kp C₂ : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    fluidBondDissipation Kp (linearPressure3D C₂ (x + ξ) - linearPressure3D C₂ x) ‖ξ‖ =
      (1 / 2) * Kp * C₂ ^ 2 * (inner ℝ onesVec3 ξ) ^ 2 / ‖ξ‖ := by
  rw [linearPressure3D_add_sub, fluidBondDissipation_def]
  ring

/-- Pointwise counterexample to radial isotropy of `fluidBondDissipation` under `linearPressure3D`:
for `δ > 0`, `K_p ≠ 0`, and `C₂ ≠ 0`, the nonzero bond `ξ = (δ/2, -δ/2, 0) ∈ B(0, δ)` satisfies
`p_w(x + ξ) - p_w(x) = 0`, so `w^f = 0 ≠ (1 / 2) K_p C₂² ‖ξ‖`. -/
theorem exists_fluidBondDissipation_linearPressure3D_ne_radial
    {δ Kp C₂ : ℝ} (hδ : 0 < δ) (hKp : Kp ≠ 0) (hC₂ : C₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ξ ≠ 0 ∧
      fluidBondDissipation Kp (linearPressure3D C₂ (x + ξ) - linearPressure3D C₂ x) ‖ξ‖ ≠
        (1 / 2) * Kp * C₂ ^ 2 * ‖ξ‖ := by
  let ξ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![δ / 2, -(δ / 2), 0]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h00 : ξ 0 = 0 := by simp [h0]
    simp only [ξ, Matrix.cons_val_zero] at h00
    linarith
  have hξ_norm_sq : ‖ξ‖ ^ 2 = δ ^ 2 / 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [ξ, abs_of_pos hδ]
    ring
  have hξ_ball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
    rw [mem_ball_zero_iff]
    have hlt_sq : ‖ξ‖ ^ 2 < δ ^ 2 := by
      rw [hξ_norm_sq]
      nlinarith
    nlinarith [norm_nonneg ξ]
  have horth : inner ℝ onesVec3 ξ = 0 := by
    rw [inner_onesVec3]
    simp [ξ]
  refine ⟨ξ, hξ_ball, hξ_ne, ?_⟩
  rw [fluidBondDissipation_linearPressure3D, horth]
  have hnorm_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ_ne
  have hC₂2 : C₂ ^ 2 ≠ 0 := pow_ne_zero 2 hC₂
  have hrhs_ne : (1 / 2 : ℝ) * Kp * C₂ ^ 2 * ‖ξ‖ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hKp) hC₂2) hnorm_ne
  simpa using hrhs_ne.symm

/-- For any affine pore-water pressure field `p_w(z) = p₀ + ⟪g, z⟫` on `ℝ³` and horizon radius
`δ ≥ 0`, integrating the exact bond dissipation micropotential over `B(x, δ)` yields
`(π K_p δ⁴ / 12) ‖g‖²`. -/
theorem peridynamicFluidDissipation_affine {Kp p₀ δ : ℝ} (hδ : 0 ≤ δ)
    (g x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation Kp (fun z ↦ p₀ + inner ℝ g z) x δ =
      (Real.pi * Kp * δ ^ 4 / 12) * ‖g‖ ^ 2 := by
  rw [peridynamicFluidDissipation_eq_integral_ball_zero]
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      fluidBondDissipation Kp ((p₀ + inner ℝ g (x + ξ)) - (p₀ + inner ℝ g x)) ‖ξ‖) =
      fun ξ ↦ ((1 / 2) * Kp) * ((inner ℝ g ξ) ^ 2 / ‖ξ‖) := by
    ext ξ
    rw [inner_add_right, fluidBondDissipation_def]
    ring
  rw [hpt, integral_const_mul, integral_ball_fin_three_inner_sq_div_norm hδ g]
  ring

/-- Spherical-horizon dissipation identity under `linearPressure3D`: for `δ ≥ 0`, integrating the
exact directional bond dissipation over `B(x, δ)` cancels off-diagonal cross terms by reflection
symmetry and yields `(π K_p δ⁴ / 4) C₂²`. -/
theorem peridynamicFluidDissipation_linearPressure3D {Kp C₂ δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ =
      (Real.pi * Kp * δ ^ 4 / 4) * C₂ ^ 2 := by
  have hfun : linearPressure3D C₂ = fun z ↦ (0 : ℝ) + inner ℝ (C₂ • onesVec3) z := by
    ext z
    rw [zero_add, linearPressure3D_eq_inner_smul]
  rw [hfun, peridynamicFluidDissipation_affine hδ, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_sq_onesVec3]
  ring

/-- Classical Darcy pore-fluid dissipation energy density `(1 / 2) k_w ‖∇p_w‖²` in an isotropic
saturated porous medium with hydraulic conductivity `k_w`. -/
noncomputable def classicalFluidDissipation (kw : ℝ) (gradP : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * kw * ‖gradP‖ ^ 2

/-- Unfolding equation for `classicalFluidDissipation`. -/
theorem classicalFluidDissipation_def (kw : ℝ) (gradP : EuclideanSpace ℝ (Fin 3)) :
    classicalFluidDissipation kw gradP = (1 / 2) * kw * ‖gradP‖ ^ 2 := rfl

/-- Tensor-quadratic form `(1 / 2) ⟪∇p_w, k_w • ∇p_w⟫` of `classicalFluidDissipation`. -/
theorem classicalFluidDissipation_eq_inner (kw : ℝ) (gradP : EuclideanSpace ℝ (Fin 3)) :
    classicalFluidDissipation kw gradP = (1 / 2) * inner ℝ gradP (kw • gradP) := by
  rw [classicalFluidDissipation_def, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

@[simp, grind =]
theorem classicalFluidDissipation_zero_cond (gradP : EuclideanSpace ℝ (Fin 3)) :
    classicalFluidDissipation 0 gradP = 0 := by
  simp [classicalFluidDissipation_def]

@[simp, grind =]
theorem classicalFluidDissipation_zero_grad (kw : ℝ) :
    classicalFluidDissipation kw 0 = 0 := by
  simp [classicalFluidDissipation_def]

@[simp, grind =]
theorem classicalFluidDissipation_neg_grad (kw : ℝ) (gradP : EuclideanSpace ℝ (Fin 3)) :
    classicalFluidDissipation kw (-gradP) = classicalFluidDissipation kw gradP := by
  simp [classicalFluidDissipation_def]

/-- Nonnegativity of `classicalFluidDissipation` for `k_w ≥ 0`. -/
theorem classicalFluidDissipation_nonneg {kw : ℝ} (hkw : 0 ≤ kw)
    (gradP : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ classicalFluidDissipation kw gradP := by
  rw [classicalFluidDissipation_def]
  positivity

/-- Fréchet derivative of an affine pressure field `z ↦ p₀ + ⟪g, z⟫` at `x ∈ ℝ³`. -/
theorem hasFDerivAt_affine_pressure (p₀ : ℝ) (g x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z ↦ p₀ + inner ℝ g z) (innerSL ℝ g) x :=
  ((innerSL ℝ g).hasFDerivAt (x := x)).const_add p₀

/-- Fréchet derivative of `linearPressure3D C₂` at `x ∈ ℝ³`, identifying its classical pressure
gradient vector as `C₂ • onesVec3`. -/
theorem hasFDerivAt_linearPressure3D (C₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (linearPressure3D C₂) (innerSL ℝ (C₂ • onesVec3)) x := by
  have hfun : linearPressure3D C₂ = fun z ↦ (innerSL ℝ (C₂ • onesVec3)) z := by
    ext z
    exact linearPressure3D_eq_inner_smul C₂ z
  rw [hfun]
  exact (innerSL ℝ (C₂ • onesVec3)).hasFDerivAt

/-- Squared Euclidean norm `‖C₂ • (1, 1, 1)‖² = 3 C₂²` of the gradient of `linearPressure3D C₂`. -/
theorem norm_sq_smul_onesVec3 (C₂ : ℝ) :
    ‖C₂ • onesVec3‖ ^ 2 = 3 * C₂ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_onesVec3]
  ring

/-- Classical Darcy fluid dissipation energy `(3 / 2) k_w C₂²` under the linear pressure gradient
`∇p_w = C₂ • (1, 1, 1)`. -/
@[simp, grind =]
theorem classicalFluidDissipation_smul_onesVec3 (kw C₂ : ℝ) :
    classicalFluidDissipation kw (C₂ • onesVec3) = (3 / 2) * kw * C₂ ^ 2 := by
  rw [classicalFluidDissipation_def, norm_sq_smul_onesVec3]
  ring

/-- Three-dimensional peridynamic hydraulic micro-conductivity `K_{p,3d} = 6 k_w / (π δ⁴)`
determined by spherical dissipation-energy equivalence with classical Darcy flow. -/
noncomputable def microConductivity3D (kw δ : ℝ) : ℝ :=
  6 * kw / (Real.pi * δ ^ 4)

/-- Unfolding equation for `microConductivity3D`. -/
theorem microConductivity3D_def (kw δ : ℝ) :
    microConductivity3D kw δ = 6 * kw / (Real.pi * δ ^ 4) := rfl

@[simp, grind =]
theorem microConductivity3D_zero_cond (δ : ℝ) : microConductivity3D 0 δ = 0 := by
  simp [microConductivity3D_def]

@[simp, grind =]
theorem microConductivity3D_zero_horizon (kw : ℝ) : microConductivity3D kw 0 = 0 := by
  simp [microConductivity3D_def]

/-- For positive hydraulic conductivity `k_w > 0` and horizon radius `δ > 0`,
`microConductivity3D kw δ > 0`. -/
theorem microConductivity3D_pos {kw δ : ℝ} (hkw : 0 < kw) (hδ : 0 < δ) :
    0 < microConductivity3D kw δ := by
  rw [microConductivity3D_def]
  positivity

/-- Scaling the horizon radius by `c` scales `microConductivity3D` by `c⁻⁴`. -/
theorem microConductivity3D_scale_horizon (kw c δ : ℝ) :
    microConductivity3D kw (c * δ) = microConductivity3D kw δ / c ^ 4 := by
  rw [microConductivity3D_def, microConductivity3D_def, mul_pow, div_div]
  ring_nf

/-- Unconditional three-dimensional fluid dissipation equivalence for arbitrary affine pressure
fields `z ↦ p₀ + ⟪g, z⟫` (`δ > 0`): setting `K_p = microConductivity3D kw δ` equates peridynamic
spherical dissipation with classical Darcy dissipation for every gradient vector `g ∈ ℝ³`. -/
theorem peridynamicFluidDissipation_microConductivity3D_affine {kw p₀ δ : ℝ} (hδ : 0 < δ)
    (g x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation (microConductivity3D kw δ) (fun z ↦ p₀ + inner ℝ g z) x δ =
      classicalFluidDissipation kw g := by
  rw [peridynamicFluidDissipation_affine hδ.le, classicalFluidDissipation_def,
    microConductivity3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4]
  ring

/-- Unconditional three-dimensional fluid dissipation equivalence for `linearPressure3D C₂`
(`δ > 0`). -/
theorem peridynamicFluidDissipation_microConductivity3D_linearPressure3D {kw C₂ δ : ℝ}
    (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation (microConductivity3D kw δ) (linearPressure3D C₂) x δ =
      classicalFluidDissipation kw (C₂ • onesVec3) := by
  rw [peridynamicFluidDissipation_linearPressure3D hδ.le, classicalFluidDissipation_smul_onesVec3,
    microConductivity3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4]
  ring

/-- General gradient characterization of `microConductivity3D`: for `δ > 0` and any nonzero
pressure gradient `g ≠ 0`, peridynamic fluid dissipation of `z ↦ p₀ + ⟪g, z⟫` equals classical
Darcy dissipation `(1 / 2) k_w ‖g‖²` if and only if `K_p = microConductivity3D kw δ`. -/
theorem peridynamicFluidDissipation_affine_eq_classical_iff {Kp kw p₀ δ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hg : g ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation Kp (fun z ↦ p₀ + inner ℝ g z) x δ =
      classicalFluidDissipation kw g ↔ Kp = microConductivity3D kw δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ peridynamicFluidDissipation_microConductivity3D_affine hδ g x⟩
  rw [peridynamicFluidDissipation_affine hδ.le, classicalFluidDissipation_def] at h
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hcoef : Real.pi * Kp * δ ^ 4 / 12 = (1 / 2) * kw := mul_right_cancel₀ hg2 h
  rw [microConductivity3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4] at hcoef ⊢
  linarith

/-- Characterization of `microConductivity3D` via `linearPressure3D C₂`: for `δ > 0` and `C₂ ≠ 0`,
peridynamic and classical Darcy fluid dissipation energies coincide if and only if
`K_p = microConductivity3D kw δ`. -/
theorem peridynamicFluidDissipation_linearPressure3D_eq_classical_iff {Kp kw C₂ δ : ℝ}
    (hδ : 0 < δ) (hC₂ : C₂ ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ =
      classicalFluidDissipation kw (C₂ • onesVec3) ↔ Kp = microConductivity3D kw δ := by
  have hg : C₂ • onesVec3 ≠ 0 := smul_ne_zero hC₂ onesVec3_ne_zero
  have hfun : linearPressure3D C₂ = fun z ↦ (0 : ℝ) + inner ℝ (C₂ • onesVec3) z := by
    ext z
    rw [zero_add, linearPressure3D_eq_inner_smul]
  rw [hfun]
  exact peridynamicFluidDissipation_affine_eq_classical_iff hδ hg x

/-- Horizon-independent ratio `C_{3d} / K_{p,3d} = 3 K^e / k_w` between the three-dimensional solid
micromodulus and hydraulic micro-conductivity (`δ > 0`, `k_w ≠ 0`). -/
theorem micromodulus3D_div_microConductivity3D {Ke kw δ : ℝ} (hδ : 0 < δ) (hkw : kw ≠ 0) :
    micromodulus3D Ke δ / microConductivity3D kw δ = 3 * Ke / kw := by
  rw [micromodulus3D_def, microConductivity3D_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  field_simp [hpi, hδ4, hkw]
  ring

/-- Joint two-phase benchmark witness confirming simultaneous positivity, solid strain-energy
equivalence, fluid dissipation-energy equivalence, horizon-independent parameter ratio, and
bond-level directional anisotropy on `ℝ³` for positive physical moduli and horizon radius. -/
theorem stabilizationParameters3D_joint_benchmark {Ke μe kw C₁ C₂ δ : ℝ}
    (hKe : 0 < Ke) (hkw : 0 < kw) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let C := micromodulus3D Ke δ
    let Kp := microConductivity3D kw δ
    0 < C ∧ 0 < Kp ∧
      0 < peridynamicIsotropicEnergy C C₁ δ ∧
      peridynamicIsotropicEnergy C C₁ δ =
        classicalElasticEnergy Ke μe (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      0 < peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ ∧
      peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ =
        classicalFluidDissipation kw (C₂ • onesVec3) ∧
      C / Kp = 3 * Ke / kw := by
  intro C Kp
  have hC : 0 < C := micromodulus3D_pos hKe hδ
  have hKp : 0 < Kp := microConductivity3D_pos hkw hδ
  have hEs_eq : peridynamicIsotropicEnergy C C₁ δ =
      classicalElasticEnergy Ke μe (C₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    peridynamicIsotropicEnergy_micromodulus3D hδ
  have hEs_pos : 0 < peridynamicIsotropicEnergy C C₁ δ := by
    rw [hEs_eq, classicalElasticEnergy_smul_one]
    have hC₁2 : 0 < C₁ ^ 2 := sq_pos_of_ne_zero hC₁
    positivity
  have hEf_eq : peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ =
      classicalFluidDissipation kw (C₂ • onesVec3) :=
    peridynamicFluidDissipation_microConductivity3D_linearPressure3D hδ x
  have hEf_pos : 0 < peridynamicFluidDissipation Kp (linearPressure3D C₂) x δ := by
    rw [hEf_eq, classicalFluidDissipation_smul_onesVec3]
    have hC₂2 : 0 < C₂ ^ 2 := sq_pos_of_ne_zero hC₂
    positivity
  exact ⟨hC, hKp, hEs_pos, hEs_eq, hEf_pos, hEf_eq,
    micromodulus3D_div_microConductivity3D hδ hkw.ne'⟩

end Papers.arxiv_2103_12259
