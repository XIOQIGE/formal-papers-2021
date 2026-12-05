module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13405.FLRWSpacetime

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FLRW Conservation Laws, 4-Index Anderson–Witting PDE Reduction, and Characteristics

This module formalizes the macroscopic covariant conservation laws, the full 4-index reduction of
the geometric Anderson–Witting relativistic BGK equation in the flat FLRW spacetime, the
characteristic initial-value problem (including a concrete counterexample to the unnormalized
`p(t) = R(t)⁻² y` formula when `R(0) ≠ 1`), and the general covariant momentum pullback equivalence
for Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles in
the FLRW spacetime* (`arXiv:2104.13405`), under standard Lean axioms.

## Main declarations

* **Covariant conservation laws (``)**:
  `Papers.arxiv_2104_13405.flrwHomogeneousFourFlow`,
  `Papers.arxiv_2104_13405.flrwRadiationTensor`,
  `Papers.arxiv_2104_13405.particleFourFlow_eq_flrwHomogeneousFourFlow`,
  `Papers.arxiv_2104_13405.energyMomentumTensor_eq_flrwRadiationTensor`,
  `Papers.arxiv_2104_13405.flrwHomogeneousFourFlow_covariantDiv`,
  `Papers.arxiv_2104_13405.flrwRadiationTensor_covariantDiv_zero`,
  `Papers.arxiv_2104_13405.flrwRadiationTensor_covariantDiv_succ`,
  `Papers.arxiv_2104_13405.flrwHomogeneousFourFlow_covariantDiv_eq_zero`,
  `Papers.arxiv_2104_13405.flrwRadiationTensor_covariantDiv_zero_eq_zero`,
  `Papers.arxiv_2104_13405.flrwRadiationTensor_covariantDiv_eq_zero`.
* **4-index Anderson–Witting PDE reduction (`` → ``)**:
  `Papers.arxiv_2104_13405.flrwChristoffel_contraction_zero`,
  `Papers.arxiv_2104_13405.flrwChristoffel_contraction_succ`,
  `Papers.arxiv_2104_13405.andersonWitting_fourIndex_transport_eq`,
  `Papers.arxiv_2104_13405.andersonWitting_fourIndex_flrw_reduction`,
  `Papers.arxiv_2104_13405.andersonWitting_flrw_reduction`,
  `Papers.arxiv_2104_13405.andersonWitting_flrw_reduction_hasFDerivAt`.
* **Characteristic IVP and Case-1 witness (``)**:
  `Papers.arxiv_2104_13405.characteristic_ivp_iff`,
  `Papers.arxiv_2104_13405.characteristic_ivp_eq_of_zero_eq_one`,
  `Papers.arxiv_2104_13405.characteristic_naive_formula_ne_initial`.
* **Covariant pullback PDE equivalence (`` ↔ ``)**:
  `Papers.arxiv_2104_13405.hasDerivAt_covariantPullback`,
  `Papers.arxiv_2104_13405.covariantPullback_pde_iff`,
  `Papers.arxiv_2104_13405.covariantPullback_pde_inverse_iff`,
  `Papers.arxiv_2104_13405.andersonWitting_covariant_pde_iff`.
-/

public section

namespace Papers.arxiv_2104_13405

open MeasureTheory

private theorem zero_ne_succ (i : Fin 3) : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm

private theorem succ_ne_succ {i j : Fin 3} (h : i ≠ j) :
    i.succ ≠ j.succ := fun e ↦ h (Fin.succ_inj.mp e)

private theorem hasFDerivAt_coord0_comp {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {g' : ℝ}
    (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x := by
  have hcomp := hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

private theorem fderiv_coord0_comp {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {g' : ℝ}
    (hg : HasDerivAt g g' (x 0)) (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0)) x v = g' * v 0 := by
  rw [(hasFDerivAt_coord0_comp hg).fderiv]
  simp [smul_eq_mul]

private theorem inner_eq_fderiv_self {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {df : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f df p) :
    inner ℝ p (WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ f p (EuclideanSpace.single i 1))) =
      fderiv ℝ f p p := by
  have hp_basis : (∑ i : Fin 3, p i • (EuclideanSpace.single i (1 : ℝ))) = p := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [PiLp.inner_apply, hf.fderiv]
  have hsum : (∑ i : Fin 3, df (EuclideanSpace.single i 1) * p i) =
      ∑ i : Fin 3, p i * df (EuclideanSpace.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlin : (∑ i : Fin 3, p i * df (EuclideanSpace.single i 1)) =
      df (∑ i : Fin 3, p i • EuclideanSpace.single i (1 : ℝ)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  calc (∑ i : Fin 3, RCLike.re (df (EuclideanSpace.single i 1) * star (p i)))
      = ∑ i : Fin 3, df (EuclideanSpace.single i 1) * p i := by simp
    _ = df p := by rw [hsum, hlin, hp_basis]

/-! ### Covariant Conservation Laws and Kinetic Moment Bridges -/

/-- Spatially homogeneous particle four-flow field `N^α(x) = n(x₀) U^α`. -/
@[expose]
noncomputable def flrwHomogeneousFourFlow (n : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  n (x 0) • landauLifshitzVelocity

/-- Definitional unfolding of `flrwHomogeneousFourFlow`. -/
theorem flrwHomogeneousFourFlow_def (n : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwHomogeneousFourFlow n x = n (x 0) • landauLifshitzVelocity := rfl

/-- Temporal component of `flrwHomogeneousFourFlow`. -/
@[simp, grind =]
theorem flrwHomogeneousFourFlow_zero (n : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwHomogeneousFourFlow n x 0 = n (x 0) := by
  rw [flrwHomogeneousFourFlow_def]
  simp

/-- Spatial components of `flrwHomogeneousFourFlow` vanish. -/
@[simp, grind =]
theorem flrwHomogeneousFourFlow_succ (n : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    flrwHomogeneousFourFlow n x i.succ = 0 := by
  rw [flrwHomogeneousFourFlow_def]
  simp

/-- Spatially homogeneous radiation tensor `T^{αβ}(x)` with `T^{00} = ε(x₀)` and
`T^{ii} = (ε(x₀) / 3) (R(x₀)²)⁻¹`. -/
@[expose]
noncomputable def flrwRadiationTensor (R ε : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (Fin.cons (ε (x 0)) (fun _ : Fin 3 ↦ (ε (x 0) / 3) * (R (x 0) ^ 2)⁻¹))

/-- Definitional unfolding of `flrwRadiationTensor`. -/
theorem flrwRadiationTensor_def (R ε : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwRadiationTensor R ε x =
      Matrix.diagonal (Fin.cons (ε (x 0)) (fun _ : Fin 3 ↦ (ε (x 0) / 3) * (R (x 0) ^ 2)⁻¹)) :=
  rfl

/-- Time-time entry `T^{00} = ε(x₀)` of `flrwRadiationTensor`. -/
@[simp, grind =]
theorem flrwRadiationTensor_zero_zero (R ε : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwRadiationTensor R ε x 0 0 = ε (x 0) := by
  rw [flrwRadiationTensor_def]
  simp

/-- Spatial diagonal entry `T^{ii} = (ε(x₀) / 3) (R(x₀)²)⁻¹` of `flrwRadiationTensor`. -/
@[simp, grind =]
theorem flrwRadiationTensor_succ_succ (R ε : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    flrwRadiationTensor R ε x i.succ i.succ = (ε (x 0) / 3) * (R (x 0) ^ 2)⁻¹ := by
  rw [flrwRadiationTensor_def]
  simp

/-- Off-diagonal entries of `flrwRadiationTensor` vanish. -/
@[simp, grind =]
theorem flrwRadiationTensor_apply_ne (R ε : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    {α β : Fin 4} (h : α ≠ β) :
    flrwRadiationTensor R ε x α β = 0 := by
  rw [flrwRadiationTensor_def]
  simp [h]

/-- Kinetic-macroscopic bridge for the particle four-flow: for any isotropic distribution `F (x 0)`
and `0 < R (x 0)`, `particleFourFlow (R (x 0)) (F (x 0))` equals `flrwHomogeneousFourFlow` for the
kinetic particle number density `n(t) = particleNumberDensity (R t) (F t)`. -/
theorem particleFourFlow_eq_flrwHomogeneousFourFlow {R : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hf : IsIsotropicDist (F (x 0))) :
    particleFourFlow (R (x 0)) (F (x 0)) =
      flrwHomogeneousFourFlow (fun t ↦ particleNumberDensity (R t) (F t)) x := by
  rw [particleFourFlow_eq_smul hR hf, flrwHomogeneousFourFlow_def]

/-- Kinetic-macroscopic bridge for the energy-momentum tensor: for an isotropic integrable
distribution `F (x 0)` with nonzero zeroth moment and `0 < R (x 0)`,
`energyMomentumTensor (R (x 0)) (F (x 0))` equals `flrwRadiationTensor` for the kinetic energy
density `ε(t) = internalEnergyPerParticle (R t) (F t) * particleNumberDensity (R t) (F t)`. -/
theorem energyMomentumTensor_eq_flrwRadiationTensor {R : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hf : IsIsotropicDist (F (x 0)))
    (hf_int : Integrable (F (x 0)))
    (hpf_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * F (x 0) p))
    (hf_ne : ∫ p : EuclideanSpace ℝ (Fin 3), F (x 0) p ≠ 0) :
    energyMomentumTensor (R (x 0)) (F (x 0)) =
      flrwRadiationTensor R
        (fun t ↦ internalEnergyPerParticle (R t) (F t) * particleNumberDensity (R t) (F t)) x := by
  have hEOS := three_mul_isotropicPressure_eq hR hf_ne
  ext α β
  rw [energyMomentumTensor_eq_landauLifshitz hR hf hf_int hpf_int hf_ne α β]
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
  · simp only [landauLifshitzVelocity_zero, mul_one, flrwInvMetricMatrix_zero_zero, mul_neg,
      flrwRadiationTensor_zero_zero]
    linarith
  · simp [zero_ne_succ]
  · simp [Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij
      simp only [landauLifshitzVelocity_succ, mul_zero, zero_add,
        flrwInvMetricMatrix_succ_succ, flrwRadiationTensor_succ_succ]
      have hP : isotropicPressure (R (x 0)) (F (x 0)) =
          internalEnergyPerParticle (R (x 0)) (F (x 0)) *
            particleNumberDensity (R (x 0)) (F (x 0)) / 3 := by linarith
      rw [hP]
    · simp [succ_ne_succ hij]

/-- Covariant divergence of the spatially homogeneous particle four-flow:
`N^α_{;α} = n' + 3 (R' / R) n`. -/
theorem flrwHomogeneousFourFlow_covariantDiv {R n : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' n' : ℝ} (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (hn' : HasDerivAt n n' (x 0)) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y α) x (stdBasis4 α)) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwHomogeneousFourFlow n x μ =
      n' + 3 * (R' / R (x 0)) * n (x 0) := by
  have hdiv : (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y α) x (stdBasis4 α)) =
      n' := by
    rw [Fin.sum_univ_succ]
    have h0 : fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y 0) x (stdBasis4 0) = n' := by
      simp_rw [flrwHomogeneousFourFlow_zero]
      rw [fderiv_coord0_comp hn' (stdBasis4 0)]
      simp
    have hi : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y i.succ) x (stdBasis4 i.succ) = 0 := by
      intro i
      simp [flrwHomogeneousFourFlow_succ]
    simp only [h0, hi, Finset.sum_const_zero, add_zero]
  have hchr : (∑ α : Fin 4, ∑ μ : Fin 4,
      flrwChristoffel R x α α μ * flrwHomogeneousFourFlow n x μ) =
      3 * (R' / R (x 0)) * n (x 0) := by
    have hμ : ∀ α : Fin 4, (∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwHomogeneousFourFlow n x μ) =
        flrwChristoffel R x α α 0 * n (x 0) := by
      intro α
      rw [Fin.sum_univ_succ]
      simp [flrwHomogeneousFourFlow_zero]
    simp_rw [hμ, Fin.sum_univ_succ, flrwChristoffel_zero_zero_zero hR hR',
      flrwChristoffel_succ_succ_zero hR hR']
    simp only [↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, zero_mul, zero_add]
    ring
  rw [hdiv, hchr]

/-- Temporal covariant divergence of the spatially homogeneous radiation tensor:
`T^{α0}_{;α} = ε' + 4 (R' / R) ε`. -/
theorem flrwRadiationTensor_covariantDiv_zero {R ε : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' ε' : ℝ} (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (hε' : HasDerivAt ε ε' (x 0)) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α 0) x (stdBasis4 α)) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ 0) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x 0 α μ * flrwRadiationTensor R ε x α μ =
      ε' + 4 * (R' / R (x 0)) * ε (x 0) := by
  have hdiv : (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α 0) x (stdBasis4 α)) =
      ε' := by
    rw [Fin.sum_univ_succ]
    have h0 : fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y 0 0) x (stdBasis4 0) = ε' := by
      simp_rw [flrwRadiationTensor_zero_zero]
      rw [fderiv_coord0_comp hε' (stdBasis4 0)]
      simp
    have hi : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y i.succ 0) x (stdBasis4 i.succ) = 0 :=
      fun i ↦ by simp
    simp only [h0, hi, Finset.sum_const_zero, add_zero]
  have hchr1 : (∑ α : Fin 4, ∑ μ : Fin 4,
      flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ 0) =
      3 * (R' / R (x 0)) * ε (x 0) := by
    have hμ : ∀ α : Fin 4, (∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ 0) =
        flrwChristoffel R x α α 0 * ε (x 0) := by
      intro α
      rw [Fin.sum_univ_succ]
      simp [flrwRadiationTensor_zero_zero, Fin.succ_ne_zero]
    simp_rw [hμ, Fin.sum_univ_succ, flrwChristoffel_zero_zero_zero hR hR',
      flrwChristoffel_succ_succ_zero hR hR']
    simp only [↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, zero_mul, zero_add]
    ring
  have hchr2 : (∑ α : Fin 4, ∑ μ : Fin 4,
      flrwChristoffel R x 0 α μ * flrwRadiationTensor R ε x α μ) =
      (R' / R (x 0)) * ε (x 0) := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ μ : Fin 4, flrwChristoffel R x 0 0 μ * flrwRadiationTensor R ε x 0 μ) = 0 := by
      rw [Fin.sum_univ_succ]
      simp [flrwChristoffel_zero_zero_zero hR hR',
        fun i : Fin 3 ↦ flrwChristoffel_zero_zero_succ hR hR' i]
    have hi : ∀ i : Fin 3,
        (∑ μ : Fin 4, flrwChristoffel R x 0 i.succ μ * flrwRadiationTensor R ε x i.succ μ) =
          (R (x 0) * R') * ((ε (x 0) / 3) * (R (x 0) ^ 2)⁻¹) := by
      intro i
      rw [Fin.sum_univ_succ]
      simp only [flrwRadiationTensor_apply_ne _ _ _ (Fin.succ_ne_zero i), mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [flrwChristoffel_zero_succ_succ hR hR']
      · intro j _ hj; rw [flrwRadiationTensor_apply_ne _ _ _ (succ_ne_succ hj.symm), mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    simp only [h0, hi, zero_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hR]
    norm_num
    ring
  rw [hdiv, hchr1, hchr2]
  ring

/-- Spatial covariant divergence of the spatially homogeneous radiation tensor vanishes:
`T^{αi}_{;α} = 0`. -/
theorem flrwRadiationTensor_covariantDiv_succ {R ε : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' ε' : ℝ} (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (hε' : HasDerivAt ε ε' (x 0))
    (i : Fin 3) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α i.succ) x (stdBasis4 α)) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ i.succ) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x i.succ α μ * flrwRadiationTensor R ε x α μ = 0 := by
  have hdiv : (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α i.succ) x
      (stdBasis4 α)) = 0 := by
    have hsq : HasDerivAt (fun t ↦ R t ^ 2) (2 * R (x 0) * R') (x 0) := by
      simpa [pow_one, mul_comm, mul_assoc] using hR'.fun_pow 2
    have hdiag : HasDerivAt (fun t ↦ (ε t / 3) * (R t ^ 2)⁻¹)
        ((ε' / 3) * (R (x 0) ^ 2)⁻¹ +
          (ε (x 0) / 3) * (-(2 * R (x 0) * R') / (R (x 0) ^ 2) ^ 2)) (x 0) :=
      (hε'.div_const 3).fun_mul (hsq.fun_inv (pow_ne_zero 2 hR))
    rw [Fin.sum_univ_succ]
    have h0 : fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y 0 i.succ) x (stdBasis4 0) = 0 := by
      simp [flrwRadiationTensor_apply_ne _ _ _ (zero_ne_succ i)]
    have hj : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y j.succ i.succ) x (stdBasis4 j.succ) = 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp_rw [flrwRadiationTensor_succ_succ]
        rw [fderiv_coord0_comp hdiag (stdBasis4 j.succ)]
        simp [Fin.succ_ne_zero]
      · simp [flrwRadiationTensor_apply_ne _ _ _ (succ_ne_succ hji)]
    simp only [h0, hj, Finset.sum_const_zero, add_zero]
  have hchr1 : (∑ α : Fin 4, ∑ μ : Fin 4,
      flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ i.succ) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hμ : μ = i.succ
    · subst hμ
      refine Fin.cases ?_ (fun j ↦ ?_) α
      · simp [flrwChristoffel_zero_zero_succ hR hR']
      · simp [flrwChristoffel_succ_succ_succ hR hR']
    · simp [flrwRadiationTensor_apply_ne _ _ _ hμ]
  have hchr2 : (∑ α : Fin 4, ∑ μ : Fin 4,
      flrwChristoffel R x i.succ α μ * flrwRadiationTensor R ε x α μ) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hαμ : α = μ
    · subst hαμ
      refine Fin.cases ?_ (fun j ↦ ?_) α
      · simp [flrwChristoffel_succ_zero_zero hR hR']
      · simp [flrwChristoffel_succ_succ_succ hR hR']
    · simp [flrwRadiationTensor_apply_ne _ _ _ hαμ]
  rw [hdiv, hchr1, hchr2]
  ring

/-- Particle-number covariant conservation law `N^α_{;α} = 0` when `d/dt (R(t)³ n(t)) = 0`. -/
theorem flrwHomogeneousFourFlow_covariantDiv_eq_zero {R n : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {R' n' : ℝ} (hR : R (x 0) ≠ 0)
    (hR' : HasDerivAt R R' (x 0)) (hn' : HasDerivAt n n' (x 0))
    (hcons : HasDerivAt (fun t ↦ R t ^ 3 * n t) 0 (x 0)) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y α) x (stdBasis4 α)) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwHomogeneousFourFlow n x μ = 0 := by
  rw [flrwHomogeneousFourFlow_covariantDiv hR hR' hn']
  have hpow : HasDerivAt (fun t ↦ R t ^ 3) (3 * R (x 0) ^ 2 * R') (x 0) := by
    simpa [Nat.cast_ofNat, mul_comm, mul_assoc] using hR'.fun_pow 3
  have heq := (hpow.mul hn').unique hcons
  apply mul_left_cancel₀ (pow_ne_zero 3 hR)
  calc R (x 0) ^ 3 * (n' + 3 * (R' / R (x 0)) * n (x 0))
      = (3 * R (x 0) ^ 2 * R') * n (x 0) + R (x 0) ^ 3 * n' := by
        field_simp [hR]
        ring
    _ = 0 := heq
    _ = R (x 0) ^ 3 * 0 := (mul_zero _).symm

/-- Energy covariant conservation law `T^{α0}_{;α} = 0` when `d/dt (R(t)⁴ ε(t)) = 0`. -/
theorem flrwRadiationTensor_covariantDiv_zero_eq_zero {R ε : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {R' ε' : ℝ} (hR : R (x 0) ≠ 0)
    (hR' : HasDerivAt R R' (x 0)) (hε' : HasDerivAt ε ε' (x 0))
    (hcons : HasDerivAt (fun t ↦ R t ^ 4 * ε t) 0 (x 0)) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α 0) x (stdBasis4 α)) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ 0) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x 0 α μ * flrwRadiationTensor R ε x α μ = 0 := by
  rw [flrwRadiationTensor_covariantDiv_zero hR hR' hε']
  have hpow : HasDerivAt (fun t ↦ R t ^ 4) (4 * R (x 0) ^ 3 * R') (x 0) := by
    simpa [Nat.cast_ofNat, mul_comm, mul_assoc] using hR'.fun_pow 4
  have heq := (hpow.mul hε').unique hcons
  apply mul_left_cancel₀ (pow_ne_zero 4 hR)
  calc R (x 0) ^ 4 * (ε' + 4 * (R' / R (x 0)) * ε (x 0))
      = (4 * R (x 0) ^ 3 * R') * ε (x 0) + R (x 0) ^ 4 * ε' := by
        field_simp [hR]
        ring
    _ = 0 := heq
    _ = R (x 0) ^ 4 * 0 := (mul_zero _).symm

/-- Full four-component energy-momentum covariant conservation `T^{αβ}_{;α} = 0` for all
`β : Fin 4` when `d/dt (R(t)⁴ ε(t)) = 0`. -/
theorem flrwRadiationTensor_covariantDiv_eq_zero {R ε : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {R' ε' : ℝ} (hR : R (x 0) ≠ 0)
    (hR' : HasDerivAt R R' (x 0)) (hε' : HasDerivAt ε ε' (x 0))
    (hcons : HasDerivAt (fun t ↦ R t ^ 4 * ε t) 0 (x 0)) (β : Fin 4) :
    (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α β) x (stdBasis4 α)) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ β) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x β α μ * flrwRadiationTensor R ε x α μ = 0 :=
  Fin.cases (flrwRadiationTensor_covariantDiv_zero_eq_zero hR hR' hε' hcons)
    (fun i ↦ flrwRadiationTensor_covariantDiv_succ hR hR' hε' i) β

/-! ### Full 4-Index Anderson–Witting PDE Reduction -/

/-- Temporal Christoffel contraction `Γ^0_{βγ} p^β p^γ = R R' ‖p‖²` along the massless
four-momentum. -/
theorem flrwChristoffel_contraction_zero {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (p : EuclideanSpace ℝ (Fin 3)) :
    (∑ β : Fin 4, ∑ γ : Fin 4,
      flrwChristoffel R x 0 β γ * contravariantFourMomentum (R (x 0)) p β *
        contravariantFourMomentum (R (x 0)) p γ) = R (x 0) * R' * ‖p‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  have h0 : (∑ γ : Fin 4, flrwChristoffel R x 0 0 γ * contravariantFourMomentum (R (x 0)) p 0 *
      contravariantFourMomentum (R (x 0)) p γ) = 0 := by
    rw [Fin.sum_univ_succ]
    simp [flrwChristoffel_zero_zero_zero hR hR',
      fun k : Fin 3 ↦ flrwChristoffel_zero_zero_succ hR hR' k]
  have hj : ∀ j : Fin 3, (∑ γ : Fin 4, flrwChristoffel R x 0 j.succ γ *
      contravariantFourMomentum (R (x 0)) p j.succ *
        contravariantFourMomentum (R (x 0)) p γ) =
      R (x 0) * R' * (p j) ^ 2 := by
    intro j
    rw [Fin.sum_univ_succ]
    simp only [flrwChristoffel_zero_succ_zero hR hR', zero_mul, zero_add,
      contravariantFourMomentum_succ]
    rw [Finset.sum_eq_single j]
    · simp [flrwChristoffel_zero_succ_succ hR hR']; ring
    · intro k _ hk; simp [flrwChristoffel_zero_succ_succ hR hR', hk.symm]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  rw [h0, zero_add]
  simp_rw [hj, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]

/-- Spatial Christoffel contraction `Γ^i_{βγ} p^β p^γ = 2 R' ‖p‖ p^i` along the massless
four-momentum. -/
theorem flrwChristoffel_contraction_succ {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' : ℝ}
    (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0)) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (∑ β : Fin 4, ∑ γ : Fin 4,
      flrwChristoffel R x i.succ β γ * contravariantFourMomentum (R (x 0)) p β *
        contravariantFourMomentum (R (x 0)) p γ) = 2 * R' * ‖p‖ * p i := by
  let pVec := contravariantFourMomentum (R (x 0)) p
  change (∑ β : Fin 4, ∑ γ : Fin 4, flrwChristoffel R x i.succ β γ * pVec β * pVec γ) = _
  rw [Fin.sum_univ_succ]
  have h0 : (∑ γ : Fin 4, flrwChristoffel R x i.succ 0 γ * pVec 0 * pVec γ) =
      (R' / R (x 0)) * (R (x 0) * ‖p‖) * p i := by
    rw [Fin.sum_univ_succ]
    simp only [flrwChristoffel_succ_zero_zero hR hR', zero_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp [pVec, flrwChristoffel_succ_zero_succ hR hR']
    · intro k _ hk; simp [flrwChristoffel_succ_zero_succ hR hR', hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hj : ∀ j : Fin 3,
      (∑ γ : Fin 4, flrwChristoffel R x i.succ j.succ γ * pVec j.succ * pVec γ) =
        if i = j then (R' / R (x 0)) * (R (x 0) * ‖p‖) * p i else 0 := by
    intro j
    rw [Fin.sum_univ_succ]
    have hs : (∑ k : Fin 3,
        flrwChristoffel R x i.succ j.succ k.succ * pVec j.succ * pVec k.succ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [flrwChristoffel_succ_succ_succ hR hR']
    rw [hs, add_zero, flrwChristoffel_succ_succ_zero hR hR']
    by_cases hij : i = j
    · subst hij; simp [pVec]; ring
    · simp [hij]
  rw [h0]
  simp_rw [hj]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hR]
  ring

/-- Algebraic 4-index reduction of the relativistic Vlasov/BGK transport operator
`p^α ∂_{x^α} F - Γ^α_{βγ} p^β p^γ ∂_{p^α} F` under spatial homogeneity (`∂_{x^i} F = 0`) and
mass-shell independence (`∂_{p^0} F = 0`). -/
theorem andersonWitting_fourIndex_transport_eq {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' : ℝ} (hR : R (x 0) ≠ 0) (hR' : HasDerivAt R R' (x 0))
    (p : EuclideanSpace ℝ (Fin 3)) {dxF dpF : Fin 4 → ℝ}
    (hdx : ∀ i : Fin 3, dxF i.succ = 0) (hdp : dpF 0 = 0) :
    let pVec := contravariantFourMomentum (R (x 0)) p
    (∑ α : Fin 4, pVec α * dxF α) -
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
      pVec 0 * (dxF 0 - 2 * (R' / R (x 0)) * ∑ i : Fin 3, p i * dpF i.succ) := by
  intro pVec
  have h1 : (∑ α : Fin 4, pVec α * dxF α) = pVec 0 * dxF 0 := by
    rw [Fin.sum_univ_succ]
    simp [hdx]
  have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α) =
      ∑ i : Fin 3, (2 * R' * ‖p‖ * p i) * dpF i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [hdp, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := flrwChristoffel_contraction_succ hR hR' p i
    calc (∑ β : Fin 4, ∑ γ : Fin 4, flrwChristoffel R x i.succ β γ * pVec β * pVec γ * dpF i.succ)
        = (∑ β : Fin 4, ∑ γ : Fin 4, flrwChristoffel R x i.succ β γ * pVec β * pVec γ) *
            dpF i.succ := by
          simp_rw [← Finset.sum_mul]
      _ = (2 * R' * ‖p‖ * p i) * dpF i.succ := by rw [hc]
  rw [h1, h2]
  simp only [pVec, contravariantFourMomentum_zero]
  have h3 : (∑ i : Fin 3, (2 * R' * ‖p‖ * p i) * dpF i.succ) =
      (R (x 0) * ‖p‖) * (2 * (R' / R (x 0)) * ∑ i : Fin 3, p i * dpF i.succ) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hR]
  rw [h3]
  ring

/-- Full 4-index algebraic equivalence between the geometric Anderson–Witting BGK equation
`` and the contravariant FLRW reduction ``. -/
theorem andersonWitting_fourIndex_flrw_reduction {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' J_val F_val : ℝ} {p : EuclideanSpace ℝ (Fin 3)} {dxF dpF : Fin 4 → ℝ}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R R' (x 0)) (hp : p ≠ 0)
    (hdx : ∀ i : Fin 3, dxF i.succ = 0) (hdp : dpF 0 = 0) :
    let pVec := contravariantFourMomentum (R (x 0)) p
    let pCov := covariantFourMomentumOfContra (R (x 0)) p
    let gradF : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ dpF i.succ)
    ((∑ α : Fin 4, pVec α * dxF α) -
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) * (J_val - F_val)) ↔
      (dxF 0 - 2 * (R' / R (x 0)) * inner ℝ p gradF = J_val - F_val) := by
  intro pVec pCov gradF
  rw [andersonWitting_fourIndex_transport_eq hR.ne' hR' p hdx hdp]
  have hinner : (∑ i : Fin 3, p i * dpF i.succ) = inner ℝ p gradF := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gradF, mul_comm]
  have hrhs : (∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) = -(R (x 0) * ‖p‖) := by
    rw [Fin.sum_univ_succ]
    simp [pCov]
  have hp0 : R (x 0) * ‖p‖ ≠ 0 := mul_ne_zero hR.ne' (norm_ne_zero_iff.2 hp)
  rw [hinner, hrhs]
  change (R (x 0) * ‖p‖) * (dxF 0 - 2 * (R' / R (x 0)) * inner ℝ p gradF) =
      -(-(R (x 0) * ‖p‖)) * (J_val - F_val) ↔
    dxF 0 - 2 * (R' / R (x 0)) * inner ℝ p gradF = J_val - F_val
  constructor
  · intro h
    exact mul_left_cancel₀ hp0 (by rw [h]; ring)
  · intro h
    rw [h]
    ring

/-- Mass-shell FLRW reduction of the Anderson–Witting relativistic BGK equation (`c = 1`, `τ = 1`):
`p^0 ∂_t F - ∑_i Γ^i_{βγ} p^β p^γ ∂_{p^i} F = -(U^μ p_μ)(J - F)` holds if and only if
`∂_t F - 2 (R' / R) (p · ∇_p F) = J - F`. -/
theorem andersonWitting_flrw_reduction {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {R' dtF J_val F_val : ℝ} {p gradF : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R R' (x 0)) (hp : p ≠ 0) :
    let pVec := contravariantFourMomentum (R (x 0)) p
    let pCov := covariantFourMomentumOfContra (R (x 0)) p
    (pVec 0 * dtF -
      ∑ i : Fin 3, (∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x i.succ β γ * pVec β * pVec γ) * gradF i =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) * (J_val - F_val)) ↔
      (dtF - 2 * (R' / R (x 0)) * inner ℝ p gradF = J_val - F_val) := by
  intro pVec pCov
  let dxF : Fin 4 → ℝ := Fin.cons dtF (fun _ : Fin 3 ↦ 0)
  let dpF : Fin 4 → ℝ := Fin.cons 0 (fun i : Fin 3 ↦ gradF i)
  have hdx : ∀ i : Fin 3, dxF i.succ = 0 := fun _ ↦ rfl
  have hdp : dpF 0 = 0 := rfl
  have h4 := andersonWitting_fourIndex_flrw_reduction (J_val := J_val) (F_val := F_val)
    hR hR' hp hdx hdp
  dsimp only at h4
  have hlhs1 : (∑ α : Fin 4, pVec α * dxF α) = pVec 0 * dtF := by
    rw [Fin.sum_univ_succ]
    simp [dxF]
  have hlhs2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α) =
      ∑ i : Fin 3, (∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x i.succ β γ * pVec β * pVec γ) * gradF i := by
    rw [Fin.sum_univ_succ]
    simp only [hdp, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    rfl
  have hgrad : WithLp.toLp 2 (fun i : Fin 3 ↦ dpF i.succ) = gradF := by
    ext i
    rfl
  have hdx0 : dxF 0 = dtF := rfl
  rw [hlhs1, hlhs2, hgrad, hdx0] at h4
  exact h4

/-- Genuine `HasFDerivAt` spacetime-momentum reduction of the geometric Anderson–Witting BGK
equation `` to `` for a spatially homogeneous distribution
`F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) → ℝ` (`F y q = F_time (y 0) q`). -/
theorem andersonWitting_flrw_reduction_hasFDerivAt
    {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' dtF J_val : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {F_time : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R R' (x 0)) (hp : p ≠ 0)
    (hF_hom : ∀ (y : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 3)),
      F y q = F_time (y 0) q)
    (hFt : HasDerivAt (fun t ↦ F_time t p) dtF (x 0))
    (hFp : DifferentiableAt ℝ (fun q ↦ F x q) p) :
    let pVec := contravariantFourMomentum (R (x 0)) p
    let pCov := covariantFourMomentumOfContra (R (x 0)) p
    let dxF : Fin 4 → ℝ := fun α ↦ fderiv ℝ (fun y ↦ F y p) x (stdBasis4 α)
    let dpF : Fin 4 → ℝ :=
      fun α ↦ fderiv ℝ (fun q4 ↦ F x (splitFourVector q4).2) pVec (stdBasis4 α)
    let gradF : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ (fun q ↦ F x q) p (EuclideanSpace.single i 1))
    HasFDerivAt (fun y ↦ F y p) (dtF • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x ∧
      fderiv ℝ (fun y ↦ F y p) x pVec = ∑ α : Fin 4, pVec α * dxF α ∧
      fderiv ℝ (fun q ↦ F x q) p p = inner ℝ p gradF ∧
      ((fderiv ℝ (fun y ↦ F y p) x pVec -
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
          -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) * (J_val - F x p)) ↔
        (dtF - 2 * (R' / R (x 0)) * inner ℝ p gradF = J_val - F_time (x 0) p)) := by
  intro pVec pCov dxF dpF gradF
  have hFx : HasFDerivAt (fun y ↦ F y p) (dtF • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x := by
    have hfun : (fun y ↦ F y p) = fun y ↦ F_time (y 0) p := funext fun y ↦ hF_hom y p
    rw [hfun]
    exact hasFDerivAt_coord0_comp hFt
  have hdx_zero : dxF 0 = dtF := by
    dsimp only [dxF]
    rw [hFx.fderiv]
    simp [smul_eq_mul]
  have hdx_succ : ∀ i : Fin 3, dxF i.succ = 0 := by
    intro i
    dsimp only [dxF]
    rw [hFx.fderiv]
    simp [smul_eq_mul, Fin.succ_ne_zero]
  have hdir_sum : fderiv ℝ (fun y ↦ F y p) x pVec = ∑ α : Fin 4, pVec α * dxF α := by
    rw [Fin.sum_univ_succ]
    simp only [hdx_zero, hdx_succ, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hFx.fderiv]
    simp [smul_eq_mul, mul_comm]
  let π_space : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
      splitFourVector.toContinuousLinearMap
  have hπ_pVec : π_space pVec = p := by
    ext i
    rfl
  have hF4_deriv : HasFDerivAt (fun q4 ↦ F x (splitFourVector q4).2)
      ((fderiv ℝ (fun q ↦ F x q) p).comp π_space) pVec := by
    change HasFDerivAt ((fun q ↦ F x q) ∘ π_space) _ pVec
    exact (hπ_pVec ▸ hFp.hasFDerivAt).comp pVec π_space.hasFDerivAt
  have hdp_zero : dpF 0 = 0 := by
    dsimp only [dpF]
    rw [hF4_deriv.fderiv, ContinuousLinearMap.comp_apply]
    have hπ0 : π_space (stdBasis4 0) = 0 := by
      ext i
      simp [π_space, Fin.succ_ne_zero]
    rw [hπ0, map_zero]
  have hdp_succ : ∀ i : Fin 3,
      dpF i.succ = fderiv ℝ (fun q ↦ F x q) p (EuclideanSpace.single i 1) := by
    intro i
    dsimp only [dpF]
    rw [hF4_deriv.fderiv, ContinuousLinearMap.comp_apply]
    have hπi : π_space (stdBasis4 i.succ) = EuclideanSpace.single i 1 := by
      ext j
      simp [π_space, PiLp.single_apply, Fin.succ_inj, eq_comm]
    rw [hπi]
  have hgrad_eq : WithLp.toLp 2 (fun i : Fin 3 ↦ dpF i.succ) = gradF := by
    ext i
    exact hdp_succ i
  have hinner : fderiv ℝ (fun q ↦ F x q) p p = inner ℝ p gradF :=
    (inner_eq_fderiv_self hFp.hasFDerivAt).symm
  have hred := andersonWitting_fourIndex_flrw_reduction (J_val := J_val) (F_val := F x p)
    hR hR' hp hdx_succ hdp_zero
  dsimp only at hred
  rw [← hdir_sum, hgrad_eq, hdx_zero] at hred
  refine ⟨hFx, hdir_sum, hinner, hred.trans ?_⟩
  rw [hF_hom x p]

/-! ### Characteristic IVP and Case-1 Discrepancy Witness -/

/-- Exact equivalence for the characteristic IVP `dp/dt = -2 (R'/R) p`, `p(0) = y` on an open
interval `I = (a, ∞)` containing `0` where `0 < R` and `HasDerivAt R (R' t) t`: the unique
solution is `p(t) = (R(0) / R(t))² • y`. -/
theorem characteristic_ivp_iff {R R' : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hR_pos : ∀ t ∈ Set.Ioi a, 0 < R t) (hR_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt R (R' t) t)
    (p : ℝ → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    ((∀ t ∈ Set.Ioi a, HasDerivAt p (-(2 * (R' t / R t)) • p t) t) ∧ p 0 = y) ↔
      ∀ t ∈ Set.Ioi a, p t = ((R 0 / R t) ^ 2) • y := by
  have h0I : (0 : ℝ) ∈ Set.Ioi a := ha
  constructor
  · rintro ⟨hp, hp0⟩ t ht
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ R s ^ 2 • p s
    have hq_zero : ∀ s ∈ Set.Ioi a, HasDerivAt q 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun u ↦ R u ^ 2) (2 * R s * R' s) s := by
        simpa [pow_one, mul_comm, mul_assoc] using (hR_deriv s hs).fun_pow 2
      have h2 := h1.smul (hp s hs)
      have hzero : R s ^ 2 • (-(2 * (R' s / R s)) • p s) + (2 * R s * R' s) • p s = 0 := by
        rw [smul_smul, ← add_smul]
        convert zero_smul ℝ (p s) using 2
        field_simp [(hR_pos s hs).ne']
        ring
      rwa [hzero] at h2
    have hqt : q t = q 0 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hq_zero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hq_zero s hs).deriv) ht h0I
    have hmul := congrArg ((R t ^ 2)⁻¹ • ·) hqt
    dsimp [q] at hmul
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (hR_pos t ht).ne'), one_smul, hp0,
      smul_smul] at hmul
    rw [hmul, div_pow, mul_comm]
    rfl
  · intro hp
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hRt : R t ≠ 0 := (hR_pos t ht).ne'
      have hloc : p =ᶠ[nhds t] fun s ↦ ((R 0 / R s) ^ 2) • y :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hp s hs
      have hpow : HasDerivAt (fun s ↦ (R s)⁻¹ ^ 2) (2 * (R t)⁻¹ * (-R' t / R t ^ 2)) t := by
        simpa [pow_one, mul_comm, mul_assoc] using ((hR_deriv t ht).inv hRt).fun_pow 2
      have hscaled := hpow.const_mul (R 0 ^ 2)
      have heq_fn : (fun s ↦ R 0 ^ 2 * (R s)⁻¹ ^ 2) = fun s ↦ (R 0 / R s) ^ 2 := by
        ext s
        rw [div_pow, div_eq_mul_inv, inv_pow]
      rw [heq_fn] at hscaled
      have hvec := hscaled.smul_const y
      have heq_der : (R 0 ^ 2 * (2 * (R t)⁻¹ * (-R' t / R t ^ 2))) • y =
          -(2 * (R' t / R t)) • p t := by
        rw [hp t ht, smul_smul]
        congr 1
        field_simp [hRt]
      rw [heq_der] at hvec
      exact hvec.congr_of_eventuallyEq hloc
    · rw [hp 0 h0I, div_self (hR_pos 0 h0I).ne', one_pow, one_smul]

/-- Under `R(0) = 1`, the characteristic solution simplifies to `p(t) = (R(t))⁻² • y`. -/
theorem characteristic_ivp_eq_of_zero_eq_one {R R' : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hR_pos : ∀ t ∈ Set.Ioi a, 0 < R t) (hR_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt R (R' t) t)
    (hR0 : R 0 = 1) {p : ℝ → EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ t ∈ Set.Ioi a, HasDerivAt p (-(2 * (R' t / R t)) • p t) t) (hp0 : p 0 = y)
    {t : ℝ} (ht : t ∈ Set.Ioi a) :
    p t = ((R t)⁻¹ ^ 2) • y := by
  simpa [hR0, one_div] using (characteristic_ivp_iff ha hR_pos hR_deriv p y).mp ⟨hp, hp0⟩ t ht

/-- Concrete discrepancy witness showing that `t ↦ R(t)⁻² • y` fails `p(0) = y` unless `R(0) = 1`:
for `R(t) = √(t + 4)` (`C = 1`, `t₀ = 4`, `R(0) = 2`) and `y = e₀`, `t ↦ R(t)⁻² • y` satisfies the
characteristic ODE on `(-4, ∞)` while evaluating to `(1/4) • y ≠ y` at `t = 0`. -/
theorem characteristic_naive_formula_ne_initial :
    let R := flrwScaleFactor 1 4
    let R' : ℝ → ℝ := fun t ↦ 1 / (2 * Real.sqrt (t + 4))
    let y := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ((R t)⁻¹ ^ 2) • y
    (∀ t ∈ Set.Ioi (-4 : ℝ), HasDerivAt p (-(2 * (R' t / R t)) • p t) t) ∧ p 0 ≠ y := by
  dsimp only
  let R := flrwScaleFactor 1 4
  let R' : ℝ → ℝ := fun t ↦ 1 / (2 * Real.sqrt (t + 4))
  let y := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ((R t)⁻¹ ^ 2) • y
  have hR_pos : ∀ t ∈ Set.Ioi (-4 : ℝ), 0 < R t :=
    fun t ht ↦ flrwScaleFactor_pos one_pos (by linarith [Set.mem_Ioi.mp ht])
  have hR_deriv : ∀ t ∈ Set.Ioi (-4 : ℝ), HasDerivAt R (R' t) t :=
    fun t ht ↦ hasDerivAt_flrwScaleFactor (by linarith [Set.mem_Ioi.mp ht])
  have hR0 : R 0 = 2 := by simp [R, flrwScaleFactor_def, show (4 : ℝ) = 2 ^ 2 by norm_num]
  have hp_eq : ∀ t ∈ Set.Ioi (-4 : ℝ), p t = ((R 0 / R t) ^ 2) • ((R 0)⁻¹ ^ 2 • y) := by
    intro t ht
    dsimp only [p]
    rw [smul_smul]
    congr 1
    field_simp [show R 0 ≠ 0 by rw [hR0]; norm_num, (hR_pos t ht).ne']
  have hode := ((characteristic_ivp_iff (by norm_num : (-4 : ℝ) < 0)
    hR_pos hR_deriv p ((R 0)⁻¹ ^ 2 • y)).mpr hp_eq).1
  refine ⟨hode, fun h ↦ ?_⟩
  have hp0 : p 0 0 = 4⁻¹ := by
    dsimp only [p, y]
    rw [PiLp.smul_apply, smul_eq_mul, hR0, PiLp.single_apply]
    norm_num
  have hy0 : y 0 = 1 := by simp [y]
  linarith [congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h]

/-! ### General Covariant Pullback PDE Equivalence (`\eqref{AW in RW}` ↔ ``) -/

/-- Covariant pullback chain rule reducing `∂_t F - 2 (R' / R) (p · ∇_p F)` along `p = R⁻² v`
to the total time derivative `d/ds F(s, R(s)⁻² v)` in covariant coordinates. -/
theorem hasDerivAt_covariantPullback {R : ℝ → ℝ} {t R' : ℝ}
    (hR : 0 < R t) (hR' : HasDerivAt R R' t)
    {F_contra : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {dF : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hF : HasFDerivAt F_contra dF (t, (R t)⁻¹ ^ 2 • v)) :
    HasDerivAt (fun s ↦ F_contra (s, (R s)⁻¹ ^ 2 • v))
      (dF (1, 0) - 2 * (R' / R t) * dF (0, (R t)⁻¹ ^ 2 • v)) t := by
  have hpow : HasDerivAt (fun s ↦ (R s)⁻¹ ^ 2) (2 * (R t)⁻¹ * (-R' / R t ^ 2)) t := by
    simpa [pow_one, mul_comm, mul_assoc] using (hR'.inv hR.ne').fun_pow 2
  have hp : HasDerivAt (fun s ↦ (R s)⁻¹ ^ 2 • v)
      (-(2 * (R' / R t)) • ((R t)⁻¹ ^ 2 • v)) t := by
    have hv := hpow.smul_const v
    have heq : (2 * (R t)⁻¹ * (-R' / R t ^ 2)) • v =
        -(2 * (R' / R t)) • ((R t)⁻¹ ^ 2 • v) := by
      rw [smul_smul]
      congr 1
      field_simp [hR.ne']
    rwa [heq] at hv
  have hpair : HasDerivAt (fun s ↦ (s, (R s)⁻¹ ^ 2 • v))
      ((1 : ℝ), -(2 * (R' / R t)) • ((R t)⁻¹ ^ 2 • v)) t :=
    (hasDerivAt_id t).prodMk hp
  have hcomp := hF.comp_hasDerivAt t hpair
  have hsplit : ((1 : ℝ), -(2 * (R' / R t)) • ((R t)⁻¹ ^ 2 • v)) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) +
        (-(2 * (R' / R t))) • ((0 : ℝ), (R t)⁻¹ ^ 2 • v) := by ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hcomp
  exact hcomp.congr_deriv (by ring)

/-- Bidirectional PDE equivalence between `\eqref{AW in RW}` and `\eqref{AW in RW 2}`: for any
covariant-coordinate distribution `F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ` differentiable at
`(t, R(t)² • p)` and positive differentiable scale factor `R`, setting `Fc s q := F s (R s ^ 2 • q)`
gives `∂_t Fc(t, p) - 2 (R' / R(t)) ⟨p, ∇_p Fc(t, p)⟩ = rhs ↔ ∂_t F(t, R(t)² p) = rhs`. -/
theorem covariantPullback_pde_iff {R : ℝ → ℝ} {t R' rhs : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R t) (hR' : HasDerivAt R R' t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (t, R t ^ 2 • p)) :
    let Fc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s q ↦ F s (R s ^ 2 • q)
    let gradFc : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ (Fc t) p (EuclideanSpace.single i 1))
    HasDerivAt (fun s ↦ Fc s p) (deriv (fun s ↦ Fc s p) t) t ∧
      HasFDerivAt (Fc t) (fderiv ℝ (Fc t) p) p ∧
      HasDerivAt (fun s ↦ F s (R t ^ 2 • p)) (deriv (fun s ↦ F s (R t ^ 2 • p)) t) t ∧
      deriv (fun s ↦ Fc s p) t - 2 * (R' / R t) * inner ℝ p gradFc =
        deriv (fun s ↦ F s (R t ^ 2 • p)) t ∧
      ((deriv (fun s ↦ Fc s p) t - 2 * (R' / R t) * inner ℝ p gradFc = rhs) ↔
        (deriv (fun s ↦ F s (R t ^ 2 • p)) t = rhs)) := by
  intro Fc gradFc
  set dF := fderiv ℝ (Function.uncurry F) (t, R t ^ 2 • p)
  have hFd : HasFDerivAt (Function.uncurry F) dF (t, R t ^ 2 • p) := hF.hasFDerivAt
  have hsq : HasDerivAt (fun s ↦ R s ^ 2) (2 * R t * R') t := by
    simpa [pow_one, mul_comm, mul_assoc] using hR'.fun_pow 2
  have hcurve : HasDerivAt (fun s ↦ (s, R s ^ 2 • p)) (1, (2 * R t * R') • p) t :=
    (hasDerivAt_id t).prodMk (hsq.smul_const p)
  have hFc_dt : HasDerivAt (fun s ↦ Fc s p) (dF (1, (2 * R t * R') • p)) t := by
    change HasDerivAt (fun s ↦ Function.uncurry F (s, R s ^ 2 • p)) _ t
    exact hFd.comp_hasDerivAt t hcurve
  have hF_dt : HasDerivAt (fun s ↦ F s (R t ^ 2 • p)) (dF (1, 0)) t := by
    change HasDerivAt (fun s ↦ Function.uncurry F (s, R t ^ 2 • p)) _ t
    have hc : HasDerivAt (fun _ : ℝ ↦ R t ^ 2 • p) 0 t := hasDerivAt_const _ _
    exact hFd.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) hc)
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (t, R t ^ 2 • q))
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        ((R t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) p :=
    (hasFDerivAt_const t p).prodMk ((hasFDerivAt_id p).const_smul (R t ^ 2))
  have hFc_dp : HasFDerivAt (Fc t)
      (dF.comp ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        ((R t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) p := by
    change HasFDerivAt (fun q ↦ Function.uncurry F (t, R t ^ 2 • q)) _ p
    exact hFd.comp p hlin
  have hsplit : ((1 : ℝ), (2 * R t * R') • p) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) +
        (2 * R t * R') • ((0 : ℝ), p) := by ext <;> simp
  have hFc_deriv_eq : deriv (fun s ↦ Fc s p) t = dF (1, 0) + (2 * R t * R') * dF (0, p) := by
    rw [hFc_dt.deriv, hsplit, map_add, map_smul, smul_eq_mul]
  have hF_deriv_eq : deriv (fun s ↦ F s (R t ^ 2 • p)) t = dF (1, 0) := hF_dt.deriv
  have hinner : inner ℝ p gradFc = R t ^ 2 * dF (0, p) := by
    rw [inner_eq_fderiv_self hFc_dp, hFc_dp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, smul_apply, ContinuousLinearMap.id_apply]
    have hsm : ((0 : ℝ), R t ^ 2 • p) = R t ^ 2 • ((0 : ℝ), p) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have hid : deriv (fun s ↦ Fc s p) t - 2 * (R' / R t) * inner ℝ p gradFc =
      deriv (fun s ↦ F s (R t ^ 2 • p)) t := by
    have hR0 : R t ≠ 0 := hR.ne'
    rw [hFc_deriv_eq, hF_deriv_eq, hinner]
    field_simp [hR0]
    ring
  refine ⟨hFc_dt.deriv ▸ hFc_dt, hFc_dp.differentiableAt.hasFDerivAt, hF_dt.deriv ▸ hF_dt,
    hid, ?_⟩
  rw [hid]

/-- Inverse-direction PDE equivalence from `\eqref{AW in RW}` to `\eqref{AW in RW 2}`: for any
contravariant distribution `Fc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ` differentiable at
`(t, R(t)⁻² • v)` and positive differentiable `R`, setting `F s w := Fc s (R(s)⁻² • w)` gives
`∂_t F(t, v) = ∂_t Fc(t, R(t)⁻² v) - 2 (R' / R(t)) ⟨R(t)⁻² v, ∇_p Fc(t, R(t)⁻² v)⟩`. -/
theorem covariantPullback_pde_inverse_iff {R : ℝ → ℝ} {t R' rhs : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} {Fc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R t) (hR' : HasDerivAt R R' t)
    (hFc : DifferentiableAt ℝ (Function.uncurry Fc) (t, (R t)⁻¹ ^ 2 • v)) :
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s w ↦ Fc s ((R s)⁻¹ ^ 2 • w)
    let p₀ : EuclideanSpace ℝ (Fin 3) := (R t)⁻¹ ^ 2 • v
    let gradFc : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ (Fc t) p₀ (EuclideanSpace.single i 1))
    HasDerivAt (fun s ↦ F s v) (deriv (fun s ↦ F s v) t) t ∧
      HasDerivAt (fun s ↦ Fc s p₀) (deriv (fun s ↦ Fc s p₀) t) t ∧
      HasFDerivAt (Fc t) (fderiv ℝ (Fc t) p₀) p₀ ∧
      deriv (fun s ↦ F s v) t =
        deriv (fun s ↦ Fc s p₀) t - 2 * (R' / R t) * inner ℝ p₀ gradFc ∧
      ((deriv (fun s ↦ F s v) t = rhs) ↔
        (deriv (fun s ↦ Fc s p₀) t - 2 * (R' / R t) * inner ℝ p₀ gradFc = rhs)) := by
  intro F p₀ gradFc
  set dFc := fderiv ℝ (Function.uncurry Fc) (t, p₀)
  have hFcd : HasFDerivAt (Function.uncurry Fc) dFc (t, p₀) := hFc.hasFDerivAt
  have hF_dt : HasDerivAt (fun s ↦ F s v)
      (dFc (1, 0) - 2 * (R' / R t) * dFc (0, p₀)) t :=
    hasDerivAt_covariantPullback hR hR' hFcd
  have hFc_dt : HasDerivAt (fun s ↦ Fc s p₀) (dFc (1, 0)) t := by
    change HasDerivAt (fun s ↦ Function.uncurry Fc (s, p₀)) _ t
    have hc : HasDerivAt (fun _ : ℝ ↦ p₀) 0 t := hasDerivAt_const _ _
    exact hFcd.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) hc)
  have hFc_dp : HasFDerivAt (Fc t)
      (dFc.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) p₀ := by
    change HasFDerivAt (fun q ↦ Function.uncurry Fc (t, q)) _ p₀
    exact hFcd.comp p₀ ((hasFDerivAt_const t p₀).prodMk (hasFDerivAt_id p₀))
  have hinner : inner ℝ p₀ gradFc = dFc (0, p₀) := by
    rw [inner_eq_fderiv_self hFc_dp, hFc_dp.fderiv]
    rfl
  have hid : deriv (fun s ↦ F s v) t =
      deriv (fun s ↦ Fc s p₀) t - 2 * (R' / R t) * inner ℝ p₀ gradFc := by
    rw [hF_dt.deriv, hFc_dt.deriv, hinner]
  refine ⟨hF_dt.deriv ▸ hF_dt, hFc_dt.deriv ▸ hFc_dt, hFc_dp.differentiableAt.hasFDerivAt,
    hid, ?_⟩
  rw [hid]

/-- End-to-end equivalence between the full 4-index geometric Anderson–Witting equation
`` and the simplified covariant-momentum PDE ``: for any
differentiable covariant distribution `F_cov` at `(x 0, R (x 0)² p)` with `0 < R (x 0)` and
`p ≠ 0`, setting `F y q := F_cov (y 0) (R (y 0)² q)`, the 4-index transport-collision equation
`\eqref{Original AW}` holds at `(x, p)` if and only if
`∂_t F_cov(x₀, R(x₀)² p) = J_val - F_cov(x₀, R(x₀)² p)`. -/
theorem andersonWitting_covariant_pde_iff
    {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {R' J_val : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} {F_cov : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R R' (x 0)) (hp : p ≠ 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F_cov) (x 0, R (x 0) ^ 2 • p)) :
    let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y q ↦ F_cov (y 0) (R (y 0) ^ 2 • q)
    let pVec := contravariantFourMomentum (R (x 0)) p
    let pCov := covariantFourMomentumOfContra (R (x 0)) p
    let dpF : Fin 4 → ℝ :=
      fun α ↦ fderiv ℝ (fun q4 ↦ F x (splitFourVector q4).2) pVec (stdBasis4 α)
    ((fderiv ℝ (fun y ↦ F y p) x pVec -
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) * (J_val - F x p)) ↔
      (deriv (fun s ↦ F_cov s (R (x 0) ^ 2 • p)) (x 0) =
        J_val - F_cov (x 0) (R (x 0) ^ 2 • p))) := by
  intro F pVec pCov dpF
  let Fc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s q ↦ F_cov s (R s ^ 2 • q)
  have hpb := covariantPullback_pde_iff (rhs := J_val - F_cov (x 0) (R (x 0) ^ 2 • p))
    hR hR' hF
  rcases hpb with ⟨hFc_dt, hFc_dp, _, _, hpde⟩
  have hred := andersonWitting_flrw_reduction_hasFDerivAt (F := F) (F_time := Fc) (J_val := J_val)
    hR hR' hp (fun _ _ ↦ rfl) hFc_dt hFc_dp.differentiableAt
  rcases hred with ⟨_, _, _, h4⟩
  exact h4.trans hpde

end Papers.arxiv_2104_13405

end
